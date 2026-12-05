"""Outward-rounded evaluations of the finite-κ theorem, d=3/4."""
from mpmath import iv

iv.dps = 45

def fraction(p, q):
    return iv.mpf(p) / q

cases = [
    (1024, fraction(1, 64), fraction(1, 4), '1.11585417', '1.11585419'),
    (16384, fraction(1, 256), fraction(1, 4), '1.38205431', '1.38205434'),
    (1000000, fraction(1, 20000), fraction(1, 20), '1.77445611', '1.77445614'),
]
for k, a, b, lo, hi in cases:
    r = iv.log(b / a)
    growth = (1 - b) / (1 + 3 * iv.exp(-k*a/4))
    speed = 2 * iv.sqrt(growth / (1 + (iv.pi/r)**2))
    assert iv.mpf(lo) < speed and speed < iv.mpf(hi)
    print(f'κ={k}, mathematical lower bound in ({lo}, {hi})')
