"""Independently compare the inner Bessel formula with reverse and physical time integration."""
from math import log, sqrt
import mpmath as mp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import kve


def closed(z,L):
    t=4*sqrt(L*z)
    return sqrt(L*z)*kve(1,t)/kve(2,t), z*kve(0,t)/kve(2,t)


def check_time(K,L,k):
    V=1/(2*L*K)
    def rhs(t,Y):
        s,q=Y
        a=s/(K+s)
        b=V*q/(1+q)
        u=V*k*q*q
        return [-a+u,L*(a-b-2*u)]
    def eq(t,Y):
        return Y[0]-Y[1]/(2*L)
    eq.terminal=True
    eq.direction=-1
    sol=solve_ivp(rhs,[0.,10+6*K*log(k+2)],[1.,0.],method="Radau",events=eq,
                  rtol=5e-11,atol=1e-15)
    assert sol.success and len(sol.t_events[0])==1
    s,q=sol.y_events[0][0]
    return k*(s+q/(2*L))


def main():
    tstar=brentq(lambda t:t*kve(0,t)-2*kve(1,t),2.,4.,xtol=1e-14)
    zstar_L=tstar*tstar/16
    mp.mp.dps=60
    t2=mp.findroot(lambda t:t*mp.besselk(0,t)-2*mp.besselk(1,t),(2,3))
    assert abs(float(t2)-tstar)<2e-14
    for L in [0.5,1.,2.]:
        zs=zstar_L/L
        samples=[zs/4,zs/2,zs,2*zs,4*zs]
        ode=solve_ivp(lambda z,y:[-2*L+2*(y[0]+y[0]**2)/z],[4096/L,samples[0]],[0.],
                      method='DOP853',rtol=3e-12,atol=2e-14,dense_output=True)
        assert ode.success
        shares=[]
        for z in samples:
            w,x=closed(z,L)
            assert abs(w-ode.sol(z)[0])<2e-10
            assert abs(x+w/(2*L)-z)<1e-13
            shares.append(x/z)
        assert sorted(shares)==shares and abs(shares[2]-0.5)<2e-14
        for K in (0.6,1.7):
            vals=[check_time(K,L,k) for k in [512,2048,8192]]
            errs=[abs(m-zs) for m in vals]
            assert errs[-1]<0.002*zs and all(b < 0.4*a for a,b in zip(errs,errs[1:])),errs
            print(f"K={K:.1f} L={L:.1f}  M*={zs:.8f}  full model k=512,2048,8192: "+
                  ", ".join(f"{m:.8f}" for m in vals))
    print(f"Bessel root t={tstar:.12f},  L*M*={zstar_L:.12f}; 15 profile comparisons and 18 full-model crossings.")


if __name__ == '__main__':
    main()
