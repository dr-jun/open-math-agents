"""Audit two OPLS-AA protein calculations from exact GROMACS trajectory frames.
Usage: python molecular.py [path to bundle's molecular_inputs directory]
Requires numpy, scipy, openmm. All position and energy comparisons use nm and kJ/mol.
"""
from pathlib import Path
import argparse
import json
import re
import struct

import numpy as np
from scipy.spatial import ConvexHull, cKDTree
from scipy.spatial.distance import pdist
from openmm import Context, Platform, VerletIntegrator, app, unit

HERE = Path(__file__).resolve().parent


def frames(path):
    """Read the documented GROMACS TRR XDR layout for our double-precision files."""
    with path.open('rb') as file:
        def unpack(spec):
            spec = '>' + spec
            return struct.unpack(spec, file.read(struct.calcsize(spec)))

        while (magic := file.read(4)):
            assert int.from_bytes(magic, 'big') == 1993
            slen, nchar = unpack('2i')
            assert slen == nchar + 1 and file.read((nchar + 3) // 4 * 4).rstrip(b'\0') == b'GMX_trn_file'
            ir, e, box, vir, pres, top, sym, x, v, f = unpack('10i')
            n, step, _ = unpack('3i')
            assert not any([ir, e, vir, pres, top, sym, v]) and box == 72 and x == 24*n
            unpack('2d')
            cell = np.array(unpack('9d')).reshape(3, 3)
            xyz = np.frombuffer(file.read(x), dtype='>f8').reshape(n, 3).astype(float)
            force = np.frombuffer(file.read(f), dtype='>f8').reshape(n, 3).astype(float) if f else None
            yield step, xyz, force, cell


def diameter(x):
    return float(pdist(x[ConvexHull(x).vertices]).max())


def closest(x):
    distances, _ = cKDTree(x).query(x, k=2)
    return float(min(distances[:, 1]))


def segment_normals(system, x, delta):
    triples = set()
    for force in system.getForces():
        if hasattr(force, 'getNumAngles'):
            for index in range(force.getNumAngles()):
                triples.add(tuple(force.getAngleParameters(index)[:3]))
        if hasattr(force, 'getNumTorsions'):
            for index in range(force.getNumTorsions()):
                a, b, c, d = force.getTorsionParameters(index)[:4]
                triples.update([(a, b, c), (b, c, d)])
    i, j, k = np.array(sorted(triples)).T
    a, b = x[i] - x[j], x[k] - x[j]
    u, v = delta[i] - delta[j], delta[k] - delta[j]
    norm = lambda arr: np.linalg.norm(arr, axis=1)
    normal = norm(np.cross(a, b))
    drift = norm(u) * norm(b) + norm(a) * norm(v) + norm(u) * norm(v)
    assert np.all(normal > drift)
    return float(max(drift/normal))


def native_rb_parameters(system, path):
    """Compare every torsion term with the parameter table compiled by grompp."""
    ff_unit = unit.kilojoule_per_mole
    coeffs, by_atoms = {}, {}
    for line in path.read_text().splitlines():
        entry = re.search(r'functype\[(\d+)\]=RBDIHS,', line)
        if entry:
            coeffs[int(entry[1])] = [float(v) for v in re.findall(r'rbcA\[\d\]=\s*([-+.\deE]+)', line)]
        term = re.search(r'type=(\d+) \(RBDIHS\)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)', line)
        if term:
            atoms = tuple(map(int, term.groups()[1:]))
            assert atoms not in by_atoms
            by_atoms[atoms] = coeffs[int(term[1])]
    rb = next(f for f in system.getForces() if f.getName()=='RBTorsionForce')
    diffs = []
    for i in range(rb.getNumTorsions()):
        a,b,c,d,*params = rb.getTorsionParameters(i)
        native = by_atoms.pop((a,b,c,d))
        imported = [u.value_in_unit(ff_unit) for u in params]
        if not np.allclose(native, imported, atol=1e-8, rtol=0):
            diffs.append(dict(atom_numbers=[a+1,b+1,c+1,d+1], imported=imported, native=native))
            rb.setTorsionParameters(i,a,b,c,d,*native)
    assert not by_atoms
    return rb.getNumTorsions(), diffs


def openmm_reference(folder, system, x0, x1, x_final, force0, e_gmx, cg_energy):
    context = Context(system, VerletIntegrator(0.001), Platform.getPlatformByName('Reference'))
    eu = unit.kilojoule_per_mole
    def energy(x):
        context.setPositions(x)
        return context.getState(energy=True).getPotentialEnergy().value_in_unit(eu)
    energies = [energy(x) for x in (x0, x1, x_final)]
    state = context.getState(forces=True)
    f = state.getForces(asNumpy=True).value_in_unit(eu / unit.nanometer)
    final_max_force = float(max(np.linalg.norm(f, axis=1)))
    # Central difference along the actual displacement at the initial point.
    direction = (x1-x0)/np.linalg.norm(x1-x0)
    h = 1e-6
    slope = (energy(x0+h*direction)-energy(x0-h*direction))/(2*h)
    expected = -float(np.sum(force0*direction))
    assert abs(slope-expected) < 3e-6*abs(expected)
    assert np.max(np.abs(np.array(energies)-np.r_[e_gmx,cg_energy])) < 0.03
    native_n, diff = native_rb_parameters(system, folder/'native_rb.txt')
    context.reinitialize()
    reconciled = [energy(x) for x in (x0, x1, x_final)]
    state = context.getState(forces=True)
    corrected = state.getForces(asNumpy=True).value_in_unit(eu / unit.nanometer)
    _, rerun_x, rerun_f, _ = next(frames(folder/'recheck.trr'))
    assert np.array_equal(rerun_x, x_final)
    max_error = float(np.max(np.linalg.norm(corrected-rerun_f, axis=1)))
    final_aligned = float(np.max(np.linalg.norm(corrected,axis=1)))
    assert max_error < 2e-4 and final_aligned < 1
    assert np.max(np.abs(np.array(reconciled)-np.r_[e_gmx,cg_energy])) < 2e-5
    return dict(openmm_energy=energies, openmm_final_fmax=final_max_force,
                directional_relative_error=abs(slope-expected)/abs(expected),
                rb_terms=native_n, different_terms=diff, shared_parameter_energies=reconciled,
                aligned_final_fmax=final_aligned, max_force_difference=max_error)


def audit(folder, small):
    top = app.GromacsTopFile(str(folder/'processed.top'))
    system = top.createSystem(nonbondedMethod=app.NoCutoff, constraints=None,
                              rigidWater=False, removeCMMotion=False)
    trajectory = list(frames(folder/'one.trr'))
    _, x0, force0, cell = next(r for r in trajectory if r[0] == 0)
    _, x1, _, _ = next(r for r in trajectory if r[0] == 1)
    n = len(x0)
    assert n == system.getNumParticles() == (1231 if small else 13164)
    size = float(cell[0, 0])
    assert np.allclose(cell, size*np.eye(3))
    cut = 6.0 if small else 10.0
    e_gmx = np.loadtxt(folder/'one.xvg', comments=['#','@'])[:, 1]
    force_max = max(np.linalg.norm(force0, axis=1))
    alpha = 0.001/force_max
    delta = x1-x0
    assert np.max(np.abs(delta-alpha*force0)) < 1e-12
    bound = alpha*np.sum(force0**2)/2
    drop = e_gmx[0]-e_gmx[1]
    dmin = closest(x0)
    movement = max(np.linalg.norm(delta, axis=1))
    dmax = diameter(x0)
    assert drop >= bound > 0 and dmin-2*movement > 0 and dmax+2*movement < cut < size/2
    plane_ratio = segment_normals(system, x0, delta)
    step, xf, _, _ = list(frames(folder/'conjugate.trr'))[-1]
    assert diameter(xf) < cut
    log = (folder/'cg_summary.txt').read_text()
    cg_energy = float(re.search(r'Potential Energy\s*=\s*([-+.\deE]+)',log)[1])
    cg_force = float(re.search(r'Maximum force\s*=\s*([-+.\deE]+)',log)[1])
    assert cg_energy < e_gmx[1] and ((cg_force < 1) == small)
    out = dict(atoms=n, residues=sum(1 for _ in top.topology.residues()),
               hydrogen=sum(a.element.symbol=='H' for a in top.topology.atoms()),
               initial=float(e_gmx[0]), after_one=float(e_gmx[1]), drop=float(drop),
               armijo_half=float(bound), initial_fmax=float(force_max), alpha=float(alpha),
               initial_min_distance=dmin, initial_diameter=dmax,
               max_increment=float(movement), max_plane_relative_bound=plane_ratio,
               cg_step=step, cg_energy=cg_energy, cg_fmax=cg_force, final_diameter=diameter(xf))
    if small:
        out.update(openmm_reference(folder, system, x0, x1, xf, force0, e_gmx, cg_energy))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('inputs', nargs='?', type=Path, default=HERE/'molecular_inputs')
    root = parser.parse_args().inputs
    print(json.dumps({name:audit(root/name, name=='1UBQ') for name in ('1UBQ','3ENL')},indent=2))
