"""Finite interval certificates for three ways in which far-field ECM can shrink."""
from mpmath import iv

iv.dps=60


def wave_test(x,d,m,angle,P,u,n):
    q=4-(m*angle/x)**2
    w=m*angle/x
    cost=w**2*(1+iv.tan(angle/2)**2)
    assert 0 < d < 1 and 0 < angle < iv.pi and q>0
    assert P < q/2-w*iv.tan(angle/2) and q/2+w*iv.tan(angle/2)<3
    assert cost<q*d*iv.exp(-n) and cost<2*(P*u/(1+3*u))*P**2
    assert m*(1+3*u)*(1+u)*(1+1/n) < P*(1-iv.exp(-x))
    return (m*angle)**2/(2+iv.sqrt(q))


def mp(s): return iv.mpf(str(s))


for x_text in ("300","1000","10000"):
    x=mp(x_text)
    # Slowly falling density, critical-scale density, faster falling density.
    first=wave_test(x,1/x,mp(".6"),mp(2),mp("1.5"),mp(".1"),mp(2))
    assert mp(".36")<first<mp(".361")
    scale=mp(1)
    slope=mp(".25")
    angle=iv.sqrt(scale*iv.exp(-4))
    middle=wave_test(x,scale/x**2,slope,angle,mp(1),mp(".25"),mp(4))
    upper=2*scale/(1+iv.sqrt(1-scale/x**2))
    assert mp(".0002861")<middle<mp(".0002863") and mp(1)<upper<mp("1.000003")
    thin=2/(x*(1+iv.sqrt(1-1/x**3)))
    assert 1/x <= thin and thin < mp("1.001")/x
    print(f"log(k)={x_text}: d=1/x test-wave score in (0.360, 0.361), "
          "d=1/x^2 score in (0.0002861, 0.0002863) and minimum-speed deficit <=1.000003, "
          "d=1/x^3 minimum-speed deficit <=1.001/x (all scores scaled by x^2).")
