"""Run double-precision GROMACS on supplied frames in a private directory."""

import os
import subprocess
from opls_io import read_frames, write_frames


def make_evaluator(exe, inputs, tmp, header):
    def run(*command, selection=None):
        v = subprocess.run(
            [exe, *command],
            cwd=tmp,
            env={**os.environ, "GMX_MAXBACKUP": "-1"},
            input=selection,
            capture_output=True,
            text=True,
        )
        if v.returncode:
            raise RuntimeError(v.stderr[-2000:])

    run(
        "grompp",
        "-f",
        inputs / "recheck.mdp",
        "-p",
        inputs / "processed.top",
        "-c",
        inputs / "boxed.gro",
        "-o",
        "model.tpr",
    )

    def evaluate(coords):
        write_frames(tmp / "test.trr", header, coords)
        run(
            "mdrun",
            "-s",
            "model.tpr",
            "-rerun",
            "test.trr",
            "-deffnm",
            "eval",
            "-ntmpi",
            "1",
            "-ntomp",
            "4",
            "-reprod",
        )
        run(
            "energy",
            "-f",
            "eval.edr",
            "-o",
            "energy.xvg",
            "-dp",
            selection="Potential\n0\n",
        )
        energy = [
            float(s.split()[1])
            for s in (tmp / "energy.xvg").read_text().splitlines()
            if s and s[0] not in "@#"
        ]
        frames = list(read_frames(tmp / "eval.trr"))
        assert len(energy) == len(coords) == len(frames)
        return [(v, z[3].ravel()) for v, z in zip(energy, frames)]

    return evaluate
