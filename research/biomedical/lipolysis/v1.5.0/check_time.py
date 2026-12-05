"""Cross-check event times in original (s,q,f) and transformed (z,q) coordinates."""
from math import log, sqrt
from scipy.integrate import solve_ivp


def check(K, L, V, kappa, eta):
    a = min(1 / (2 * (K + 1)), L * V / (1 + 2 * L))
    end = -log(eta) / a + 1
    prediction = 2 * (1 - eta) - 2 * K * log(eta)
    allowance = (2 * (1/(2*L) + V*(K+1)) / (a*sqrt(K*V*kappa))
                 * (1/sqrt(eta) - 1))

    def original(t, state):
        s, q, f = state
        h1, h2, transfer = s/(K+s), V*q/(1+q), V*kappa*q*q
        return [-h1 + transfer, L*(h1-h2-2*transfer), h1+h2]

    def transformed(t, state):
        z, q = state
        s = z - q/(2*L)
        return [-(s/(K+s) + V*q/(1+q))/2,
                L*(s/(K+s) - V*q/(1+q) - 2*V*kappa*q*q)]

    def release_event(t, state):
        return 1 - state[2]/2 - eta

    def pool_event(t, state):
        return state[0] - eta

    def run(rhs, state, event, method):
        event.direction = -1
        event.terminal = True
        sol = solve_ivp(rhs, (0, end), state, events=event, rtol=2e-10,
                        atol=min(1e-13, eta*1e-10), method=method)
        assert sol.success and len(sol.t_events[0]) == 1
        return sol.t_events[0][0], sol.y_events[0][0]

    t1, (s, q, f) = run(original, [1, 0, 0], release_event, "Radau")
    t2, (z, q2) = run(transformed, [1, 0], pool_event, "DOP853")
    assert abs(t1-t2) < 5e-7 and abs(q-q2) < 2e-9
    assert abs((s+q/(2*L))-eta) < 1e-10
    assert abs(t1-prediction) <= allowance
    print(f"K={K:g}, L={L:g}, V={V:g}, k={kappa:g}, η={eta:.6g}: "
          f"t={t1:.8f}, prediction={prediction:.8f}, "
          f"error={t1-prediction:+.8f}, allowed={allowance:.8f}")


if __name__ == "__main__":
    for kappa in (64, 256, 1024, 4096):
        for eta in (.5, 4/kappa):
            check(1, 1, 1, kappa, eta)
    check(.4, 1.6, 2.3, 512, .1)
    check(1.8, .6, .3, 512, .25)
