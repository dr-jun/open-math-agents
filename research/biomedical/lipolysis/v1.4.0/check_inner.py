"""Integrate the published variables to depletion, then compare exact and limiting trajectories."""
from math import log
import numpy as np
from scipy.integrate import solve_ivp


def integrate(rhs, span, initial, method, *, event=None, points=None):
    sol = solve_ivp(rhs, span, initial, method=method, rtol=3e-11, atol=1e-13,
                    events=event, t_eval=points)
    assert sol.success, sol.message
    return sol


def measure(K, L, V, kappa, method):
    delta = 1 / kappa
    entry_rate = min(1/(4*(K+1)), V*L/(1+L))
    time_bound = log(kappa)/entry_rate

    def physical(t, state):
        s, q = state
        m = s / (K+s)
        return [-m+V*kappa*q*q, L*(m-V*(q/(1+q)+2*kappa*q*q))]

    def threshold(t, state):
        return kappa*(state[0]+state[1]/L)-4/3
    threshold.direction = -1
    threshold.terminal = True
    start = integrate(physical, (0., time_bound), (1., 0.), method, event=threshold)
    assert len(start.t_events[0]) == 1
    ts = start.t_events[0][0]
    assert ts <= time_bound
    inner_initial = kappa * start.y_events[0][0]
    M = 4/3

    def rhs(param):
        def reaction(t, state):
            x, y = state
            m = x / (K+param*x)
            return [-m+V*y*y, L*(m-V*(y/(1+param*y)+2*y*y))]
        return reaction

    grid = np.linspace(0., 15., 501)
    limit = integrate(rhs(0.), (0., 15.), inner_initial, method, points=grid)
    exact = integrate(rhs(delta), (0., 15.), inner_initial, method, points=grid)
    original = integrate(physical, (0., 15.), inner_initial/kappa, method, points=grid)
    assert np.max(np.abs(original.y - exact.y/kappa)) < 3e-10
    weighted_error = (np.abs(limit.y[0]-exact.y[0]) +
                      0.75/L*np.abs(limit.y[1]-exact.y[1]))/kappa
    rate = min(1/(4*K), L*V)
    bound = delta**2 * ((7/4)*M**2/K**2 + 0.75*V*(L*M)**2) / rate
    observed = np.max(weighted_error)
    assert 0 < observed < bound
    return ts, observed, bound


for K, L, V in [(1., 1., 1.), (0.5, 0.8, 1.5)]:
    for kappa in (32, 128, 512):
        a = measure(K, L, V, kappa, 'DOP853')
        b = measure(K, L, V, kappa, 'Radau')
        assert np.allclose(a, b, rtol=1e-6, atol=3e-11)
        print(f'K={K:g} L={L:g} V={V:g} kappa={kappa}: entry={a[0]:.6f}, '
              f'sampled physical error={a[1]:.7e}, all-time bound={a[2]:.7e}')
