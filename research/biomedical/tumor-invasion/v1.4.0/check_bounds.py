"""Interval certificates for tangent_wave, independently evaluated at finite x=log κ."""
from mpmath import iv

iv.dps = 60
cases = [
    ("8", ".75", ".6", "2", "1.5", ".1", "2", ".3605", ".3606"),
    ("50", ".5", "1", "2.4", "1.65", ".03", "3", "1.4402", "1.4403"),
    ("3000", ".25", "1.6", "2.8", "1.88", ".006", "8", "5.0175", "5.0177"),
    ("100000", ".9", "1.75", "3.03", "1.93", ".005", "15", "7.0291", "7.0292"),
]
for case in cases:
    x, d, m, angle, P, u, M, lower, upper = map(iv.mpf, case)
    assert 0 < d < 1 and 0 < angle < iv.pi and min(x, m, P, u, M) > 0
    tau = iv.exp(-x)
    w = m * angle / x
    q = 4 - w**2
    T = iv.tan(angle / 2)
    residual = w**2 * (1 + T**2)
    assert q > 0 and P < q / 2 - w * T and q / 2 + w * T < 3
    assert residual < q * d * iv.exp(-M)
    assert residual < 2 * P * u / (1 + 3 * u) * P**2
    assert m * (1 + 3*u) * (1+u) * (1+1/M) < P * (1-tau)
    score = (m * angle)**2 / (2 + iv.sqrt(q))
    assert lower < score < upper
    print(f"log(k)={case[0]}, d={case[1]}: scaled deficit of constructed speed in ({case[-2]}, {case[-1]})")
