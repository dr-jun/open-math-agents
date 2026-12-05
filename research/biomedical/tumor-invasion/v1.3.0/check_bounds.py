"""Enclose the speed of the constructed wave at four exact trial points."""
from mpmath import iv

iv.dps = 45
for k, time, lower, upper in [
    (16, '0.029920168', '1.88024447', '1.88024449'),
    (1024, '0.002766334', '1.98893460', '1.98893462'),
    (16384, '0.000306939', '1.99877223', '1.99877226'),
    (1000000, '0.000008603', '1.99996558', '1.99996560'),
]:
    t = iv.mpf(time)
    first = iv.mpf('0.75') * iv.exp(-k*t)
    second = -8 * iv.expm1(-2*t)
    if first < second:
        gain = first
    elif second < first:
        gain = second
    else:
        raise ArithmeticError("precision insufficient to certify minimum")
    speed = iv.sqrt(4 - gain)
    assert iv.mpf(lower) < speed and speed < iv.mpf(upper)
    print(f'k={k}, t={time}, certified wave speed in ({lower}, {upper})')
