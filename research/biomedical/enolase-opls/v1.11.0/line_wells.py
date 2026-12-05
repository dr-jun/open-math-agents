"""Locate stationary points on both sides of two previously measured negative-curvature directions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import numpy as np
from scipy.optimize import brentq
from evaluate_frames import make_evaluator
from opls_io import executable, read_frames

root=Path(__file__).resolve().parent
for branch in ("minus","plus"):
    ((header,_,x,_),)=read_frames(root/f"refined-{branch}.trr")
    assert x.shape==(13164,3)
    with TemporaryDirectory() as tmp:
        evaluate=make_evaluator(executable(sys.argv[1]),root/"enolase-input",Path(tmp),header)
        ((base,force),)=evaluate([x])
        axes=np.eye(3)
        rigid=[np.tile(a,len(x)) for a in axes]+[np.cross(a,x-x.mean(axis=0)).ravel() for a in axes]
        basis,_=np.linalg.qr(np.column_stack([*rigid,force]))
        mode=np.load(root/f"mode-{branch}.npy").ravel()
        d=(mode-basis@(basis.T@mode)).reshape(x.shape)
        d/=np.linalg.norm(d,axis=1).max()
        sqnorm=np.sum(d*d)
        assert abs(force@d.ravel())<5e-7
        # Check the whole scanned segment against periodic images and the real-space cutoff.
        assert np.array_equal(np.frombuffer(header[1],dtype=">f8").reshape(3,3),24*np.eye(3))
        maxdist=max(np.max(np.linalg.norm(x+sign*.12*d-12,axis=1)) for sign in (1,-1))
        assert 2*maxdist<10<24-2*maxdist
        for sign in (-1,1):
            direction=sign*d
            sizes=(.0001,.0003,.001,.003,.006,.012,.025,.05,.08,.12)
            def slope(f): return -float(f@direction.ravel())
            rows=evaluate([x+t*direction for t in sizes])
            slopes=[slope(f) for _,f in rows]
            i=next(i for i in range(len(slopes)-1) if slopes[i]<0<slopes[i+1])
            low,high=sizes[i:i+2]
            def derivative(t): return slope(evaluate([x+t*direction])[0][1])
            t=brentq(derivative,low,high,xtol=1e-11,rtol=1e-12)
            h=min(1e-5,t/100)
            orbit=[x+(t+a)*direction for a in (-2*h,-h,0,h,2*h)]
            (em2,fm2),(em,fm),(en,fc),(ep,fp),(ep2,fp2)=evaluate(orbit)
            curv1=(slope(fp)-slope(fm))/(2*h*sqnorm)
            curv2=(slope(fp2)-slope(fm2))/(4*h*sqnorm)
            force_max=np.max(np.linalg.norm(fc.reshape(-1,3),axis=1))
            broad=min(.1*t, .0003)
            (el,_),(er,_)=evaluate([x+(t-broad)*direction,x+(t+broad)*direction])
            margin=min(el-en,er-en)
            assert margin>1e-8
            assert en < base and slope(fm)<0<slope(fp) and slope(fm2)<0<slope(fp2)
            assert min(curv1,curv2)>0 and abs(curv1-curv2)<.01*curv1
            assert abs(slope(fc))<2e-5 and force_max>.1
            print(f"{branch}, sign={sign:+d}: h*={t:.9f} nm, deltaE={en-base:.9f} kJ/mol, "
                  f"bracket slopes={slope(fm):.6f},{slope(fp):.6f}, "
                  f"curvatures={curv1:.6f},{curv2:.6f} kJ/(mol nm^2), "
                  f"max force={force_max:.6f} kJ/(mol nm), bracket energy margin={margin:.9f} kJ/mol")
