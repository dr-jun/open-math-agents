"""Check the polynomial certificate with rational arithmetic, and the original residual separately."""
from fractions import Fraction as Q
from math import exp, sqrt


def main():
    doses = [Q(1, 10), Q(1, 4), Q(1, 2), Q(16, 25)]
    for d in doses:
        for j in range(257):
            t = Q(j, 256)
            slack = 2*(1-d+d*t*t) - d*(1+t)
            assert slack == (16-25*d)/8 + 2*d*(t-Q(1,4))**2 >= 0
            assert (3-2*t)*(1-d+d*t*t)-1 == (1-t)*slack
        for factor in [0.01, 0.5, 1.0]:
            den = float(d)
            b = 2*(1-den)
            c = 2*sqrt(1-den)
            k = 2*b*factor
            for s in [0.001, 0.02, 0.2, 0.5, 1, 2, 5, 15]:
                e = exp(-b*s)
                h, hp, hpp = 1-e, b*e, -b*b*e
                coefficient = (1-den)/(1-den+den*exp(-k*s))
                residual = hp*hp+h*hpp-c*c*hp+c*c*coefficient*(1-h)
                assert residual < 1e-14
    assert (1-Q(1,2))/Q(1,2) == 1 < 2
    assert 4*(1-Q(1,2)) == 2
    print("1028 exact rational checks; 96 direct derivative residual checks.")
    print("d=1/2, k=2, proposed threshold=1, exact dimensionless minimum=sqrt(2).")
    print("At d=16/25, t=1/4 the bound is attained; this identifies this test profile's density limit.")


if __name__ == "__main__":
    main()
