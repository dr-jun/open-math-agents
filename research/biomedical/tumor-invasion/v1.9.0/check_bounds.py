"""Check the profile algebra and finite sufficient inequalities independently."""
from fractions import Fraction
from mpmath import iv
import sympy as sym

c, h, e, v = sym.symbols("c h e v", positive=True)
D = h*v/(e+v)
F = (1-v)*(D-c**2)
dv = -D
capacity = h/(e+v)*(1-h*v/(c**2*(e+v))) + (1-v)*h**2*e/(c**2*(e+v)**3)
assert sym.simplify(sym.diff(F, v)*dv + c**2*v*capacity) == 0
s = (1-v-e*sym.log(v))/h
assert sym.simplify(sym.diff(s, v)*dv-1) == 0

# x = sqrt(log-odds/k). Bound the minimum in units of 1/x.
# Interval arithmetic is used only to certify each strict test. The grid
# selects a barrier and does not sample the continuum of wave profiles.
iv.dps = 55

def interval(r):
    return iv.mpf(r.numerator) / r.denominator

def certified(k, x, q):
    speed = interval(q)/x
    for i in range(50, 100):
        fraction = iv.mpf(i)/100
        slope = fraction*speed**2
        width = slope/(4*speed)
        if not (width < iv.mpf(1)/2):
            continue
        split = (1-width-width*iv.log(width))/slope
        log_front_limit = iv.log(slope*(1-fraction)/2)
        if k*(split-x**2) < log_front_limit:
            return i
    return None

print("Implicit ramp derivative and flux residual identities passed.")
for k in [Fraction(1, 4), Fraction(1), Fraction(4)]:
    for x in [10, 100, 1000, 10000]:
        for j in range(101, 301):
            q = Fraction(j,100)
            choice = certified(interval(k), x, q)
            if choice is not None:
                print(f"k={k}, x={x}: {x}/{x+2} <= x*c_min <= {q}; h/c^2={choice}/100")
                break
        else:
            raise AssertionError((k,x))
