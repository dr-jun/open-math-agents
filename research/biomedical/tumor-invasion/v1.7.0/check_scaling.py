"""Evaluate the original test-profile residual and the two-parameter coefficient bound."""
from itertools import product
from math import exp,expm1


def coef(k,d,s):
    return (1-d)/(1-d+d*exp(-k*s))


def main():
    n=0
    for d in (0.001,0.1,0.25,0.5,0.64,2/3):
        kmax=4*(1-d)**2/d
        for f,s in product((0.025,0.3,1),(1e-6,0.01,0.15,0.5,2.,10.)):
            k=f*kmax
            b=2*(1-d)
            u=exp(-b*s)
            h=-expm1(-b*s)
            hp=b*u
            hpp=-b*hp
            q=4*(1-d)
            residual=hp*hp+h*hpp-q*hp+q*coef(k,d,s)*u
            assert residual<=5e-15
            n+=1
    print(f"{n} critical-speed residual checks, including d=2/3 and d=0.001.")
    n=0
    for k,l,d,e,s in product((0.1,1.,10.),(0.25,2.,20.),(0.,0.15,0.6,0.95),
                             (0.,0.3,0.75,0.99),(0.,0.01,0.5,1.,8.)):
        r=max(1.,l/k,(1-e)/(1-d))
        assert coef(l,e,s)<=r*coef(k,d,r*s)+1e-14
        n+=1
    print(f"{n} joint rate/density coefficient checks against the unapproximated coefficient.")


if __name__=='__main__':
    main()
