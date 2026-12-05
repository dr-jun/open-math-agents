"""Double-precision GROMACS frames and a bonded sparse preconditioner."""

import struct
from pathlib import Path
import shutil

import numpy as np
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import factorized


def executable(name):
    return Path(shutil.which(str(name)) or name).resolve()


def read_frames(path):
    with path.open("rb") as stream:
        while first := stream.read(4):
            assert struct.unpack(">i", first)[0] == 1993
            pre = stream.read(8)
            _, nchar = struct.unpack(">2i", pre)
            version = stream.read((nchar + 3) // 4 * 4)
            sizes = struct.unpack(">10i", stream.read(40))
            n, step, order = struct.unpack(">3i", stream.read(12))
            assert n == 13164 and sizes[:7] == (0, 0, 72, 0, 0, 0, 0)
            assert sizes[7] in (0, 24*n) and sizes[8] == 0 and sizes[9] in (0, 24*n)
            if sizes[7] == 0:
                # Some minimizers append a force-only frame without its coordinates.
                assert sizes[9] == 24*n
                assert len(stream.read(16+sum(sizes))) == 16+sum(sizes)
                continue
            stream.read(16)
            box = stream.read(72)
            coords = (
                np.frombuffer(stream.read(24 * n), dtype=">f8")
                .astype(float)
                .reshape(-1, 3)
            )
            f = (
                np.frombuffer(stream.read(sizes[9]), dtype=">f8")
                .astype(float)
                .reshape(-1, 3)
            )
            yield (first + pre + version, box, order), step, coords, f


def write_frames(path, header, coords):
    pre, box, order = header
    with path.open("wb") as stream:
        for step, x in enumerate(coords):
            n = len(x)
            stream.write(pre + struct.pack(">10i", 0, 0, 72, 0, 0, 0, 0, 24 * n, 0, 0))
            stream.write(struct.pack(">3i2d", n, step, order, float(step), 0.0))
            stream.write(box + x.astype(">f8").tobytes())


def preconditioner(top, x, ridge=2000.0):
    """Positive bonded Gauss–Newton model plus diagonal stiffness."""
    section = ""
    start = count = 0
    edges, angles = [], []
    for line in top.read_text().splitlines():
        words = line.partition(";")[0].strip()
        if not words:
            continue
        if words.startswith("["):
            section = words.strip("[] ")
            if section == "moleculetype":
                start += count
                count = 0
            continue
        fields = words.split()
        if section == "atoms":
            count += 1
        elif section == "bonds":
            edges.append([start + int(i) - 1 for i in fields[:2]])
        elif section == "angles":
            angles.append([start + int(i) - 1 for i in fields[:3]])
    assert start + count == len(x)

    def matrix(ids, vectors):
        rows = np.broadcast_to(np.arange(len(ids))[:, None, None], vectors.shape)
        cols = 3 * ids[:, :, None] + np.arange(3)
        return coo_matrix(
            (vectors.ravel(), (rows.ravel(), cols.ravel())), shape=(len(ids), x.size)
        ).tocsr()

    ids = np.array(edges)
    v = x[ids[:, 0]] - x[ids[:, 1]]
    u = v / np.linalg.norm(v, axis=1)[:, None]
    bonds = matrix(ids, np.stack((u, -u), axis=1))
    ids = np.array(angles)
    va = x[ids[:, 0]] - x[ids[:, 1]]
    vb = x[ids[:, 2]] - x[ids[:, 1]]
    da, db = (np.linalg.norm(v, axis=1)[:, None] for v in (va, vb))
    a, b = va / da, vb / db
    cos = np.sum(a * b, axis=1)[:, None]
    sin = np.sqrt(1 - cos * cos)
    ga, gb = (cos * a - b) / (da * sin), (cos * b - a) / (db * sin)
    bends = matrix(ids, np.stack((ga, -ga - gb, gb), axis=1))
    H = 300000 * (bonds.T @ bonds) + 450 * (bends.T @ bends) + ridge * eye(x.size)
    return factorized(H.tocsc())
