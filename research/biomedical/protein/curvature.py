"""Recompute or read the GROMACS Cartesian Hessian for polished ubiquitin.
python curvature.py --gmx /path/to/gmx_d   # or --matrix /path/to/hessian.mtx
The six rigid translations/rotations are projected away. SciPy LAPACK obtains
the algebraically lowest internal modes; forces from matched OpenMM parameters
provide an independent finite-difference test along the lowest mode.
"""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import numpy as np
from scipy.linalg import eigh
from openmm import app, Context, Platform, VerletIntegrator, unit
from molecular import frames, native_rb_parameters

ROOT=Path(__file__).resolve().parent/'molecular_inputs'/'1UBQ'


def read_matrix(path):
    with path.open('rb') as f:
        magic, n, size = struct.unpack('>3i',f.read(12))
        assert magic==0x34ce8fd2 and n==size+1
        f.read((size+3)//4*4)
        prec, n, cols, kind, symmetric, nrows=struct.unpack('>6i',f.read(24))
        assert prec==kind==symmetric==1 and n==cols==nrows==3693
        counts=np.frombuffer(f.read(4*n),dtype='>i4')
        h=np.zeros((n,n))
        for i,count in enumerate(counts):
            data=np.frombuffer(f.read(int(count)*12), dtype=[('column','>i4'),('value','>f8')])
            col=data['column']
            assert np.all(col>=i) and np.all(col<n) and len(np.unique(col))==count
            h[i,col]=h[col,i]=data['value']
        assert not f.read(1)
    return h


def calculate(matrix):
    h=read_matrix(matrix)
    x=next(frames(ROOT/'polish.trr'))[1]
    centered=x-x.mean(axis=0)
    axes=np.eye(3)
    motions=[np.broadcast_to(a,x.shape).ravel() for a in axes]
    motions += [np.cross(a,centered).ravel() for a in axes]
    q,r=np.linalg.qr(np.stack(motions,axis=1))
    assert min(np.abs(np.diag(r)))>1
    z=h@q
    # H restricted to the complement, with artificial eigenvalue 10^5 on
    # the removed directions. Confirm all retained vectors are orthogonal.
    rigid_coupling=float(np.linalg.norm(z,ord=2))
    g=z@q.T
    h-=g+g.T
    h+=q@(q.T@z+1e5*np.eye(6))@q.T
    vals,vec=eigh(h,subset_by_index=(0,5),driver='evr')
    assert max(vals)<1e5 and np.linalg.norm(q.T@vec)<1e-6
    residual=float(np.max(np.linalg.norm(h@vec-vec*vals,axis=0)))
    assert residual<1e-3
    system=app.GromacsTopFile(str(ROOT/'processed.top')).createSystem(nonbondedMethod=app.NoCutoff,
                       constraints=None,rigidWater=False,removeCMMotion=False)
    native_rb_parameters(system,ROOT/'native_rb.txt')
    context=Context(system,VerletIntegrator(.001),Platform.getPlatformByName('Reference'))
    fu=unit.kilojoule_per_mole/unit.nanometer
    def force(y):
        context.setPositions(y)
        return context.getState(forces=True).getForces(asNumpy=True).value_in_unit(fu)
    mode=vec[:,0].reshape(x.shape)
    central=[]
    for eps in (1e-4,3e-5,1e-5):
        central.append(float(-np.sum(mode*(force(x+eps*mode)-force(x-eps*mode)))/(2*eps)))
    assert max(abs(v-vals[0]) for v in central)<0.02
    return dict(lowest_internal_eigenvalues=vals.tolist(),rigid_coupling=rigid_coupling,
                eigensolver_max_residual=residual,openmm_along_first=central,
                openmm_final_fmax=float(max(np.linalg.norm(force(x),axis=1))))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--matrix',type=Path);p.add_argument('--gmx',default='gmx_d')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='ubq-modes-') as tmp:
        proj=args.matrix
        if proj is None:
            exe=shutil.which(args.gmx)
            if not exe:p.error('Supply --gmx for GROMACS or --matrix for a saved Hessian')
            exe=str(Path(exe).resolve())
            subprocess.run([exe,'grompp','-f',str(ROOT/'modes.mdp'),'-c',str(ROOT/'boxed.gro'),'-t',str(ROOT/'polish.trr'),'-p',str(ROOT/'processed.top'),'-o','modes.tpr'],cwd=tmp,check=True)
            subprocess.run([exe,'mdrun','-s','modes.tpr','-deffnm','modes','-mtx','hessian.mtx','-ntmpi','1','-ntomp','2','-reprod'],cwd=tmp,check=True)
            proj=Path(tmp)/'hessian.mtx'
        print(json.dumps(calculate(proj),indent=2))
