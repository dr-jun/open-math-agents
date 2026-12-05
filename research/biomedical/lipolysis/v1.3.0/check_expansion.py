"""Check residual coefficients symbolically and integrate the unapproximated system."""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

s, e, K, L, V = sp.symbols('s e K L V', positive=True)
m = s / (K + s)
mp, mpp = sp.diff(m, s), sp.diff(m, s, 2)
A = sp.sqrt(m/(2*V))
B = -sp.Rational(1, 4) + mp/(16*L*V)
C = (A**2 - B - 2*B**2)/(4*A) - mp*B/(8*L*V*A) + m*mpp/(128*L**2*V**2*A)
graph = A + e*B + e**2*C
# Multiply the graph-invariance residual by its known nonzero denominator.
res = ((1+e*graph) * (e*sp.diff(graph, s)*(-m+V*graph**2) - L*(m-2*V*graph**2))
       + L*V*e*graph)
for i in range(3):
    assert sp.simplify(sp.diff(res, e, i).subs(e, 0)) == 0
print("Residual coefficients through ε² vanish in the original rational equations.")
coeff = sp.lambdify((s,K,L,V), (A,B,C), 'numpy')

def integrate(eps, K0, L0, V0, target, method):
    def rhs(_, state):
        sub, scaled = state
        rate = sub/(K0+sub)
        return [-rate+V0*scaled**2, L0/eps*(rate-V0*(eps*scaled/(1+eps*scaled)+2*scaled**2))]
    def event(_, state):
        return state[0]-target
    event.direction = -1
    event.terminal = True
    sol = solve_ivp(rhs, (0, 200), (1.,0.), events=event, method=method,
                    rtol=1e-12, atol=1e-14)
    if not sol.success or sol.t_events[0].size != 1:
        raise ArithmeticError(sol.message)
    return eps*sol.y_events[0][0,1]

for parameters in [(1.,1.,1.,0.5), (0.5,0.8,1.5,0.7)]:
    k0,l0,v0,target = parameters
    a,b,c = coeff(target,k0,l0,v0)
    previous = None
    for eps in (1/16, 1/32, 1/64, 1/128):
        reference = integrate(eps,*parameters,'Radau')
        independent = integrate(eps,*parameters,'DOP853')
        assert abs(reference-independent)<3e-12
        old = eps*a+eps**2*b
        corrected = old+eps**3*c
        err = abs(corrected-reference)
        assert 0 < err < abs(old-reference)
        slope = None if previous is None else np.log2(previous/err)
        print(f'K={k0:g} L={l0:g} V={v0:g} s={target:g} ε={eps:.7f} '
              f'|q−q₂|={abs(old-reference):.4e} |q−q₃|={err:.4e}')
        if eps == 1/128:
            assert 3.75 < slope < 4.25
        previous = err
