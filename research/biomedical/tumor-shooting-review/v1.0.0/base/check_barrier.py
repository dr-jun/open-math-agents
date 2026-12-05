"""Evaluate the source flux by differentiation, independently of its polynomial reduction."""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 85
count = 0
for den in ("0.001", "0.1", "0.5", "0.75", "0.9", "0.99", "0.9999"):
    d = mp.mpf(den)
    b = 2*(1-d)
    for mult in ("0.01", "0.75", "1", "1.5", "2"):
        k = mp.mpf(mult)*(1-d)/d
        for factor in ("1", "1.3", "3"):
            c = 2*mp.sqrt(1-d)*mp.mpf(factor)
            for u in ("0.00000001", "0.001", "0.1", "0.7", "1", "2", "3"):
                s = mp.mpf(u)/b
                def H(t):
                    return -mp.expm1(-mp.expm1(b*t))
                def flux(t):
                    return H(t)*(mp.diff(H,t)-c*c)
                a = (1-d)/(1-d+d*mp.exp(-k*s))
                residual = mp.diff(flux,s)+c*c*a*(1-H(s))
                assert residual < 0
                assert 0 < H(s) < 1 and H(s) <= b*s
                assert a <= (1-d)*mp.exp(b*s)
                count += 1
print(f"Independent high-precision flux and profile checks: {count}")
d = Fraction(3,4)
k = 2*(1-d)/d
assert k == Fraction(2,3) and 4*(1-d) == 1
print("Figure 2b density d=3/4: cutoff 1/3, rate 2/3, exact least speed 1.")
