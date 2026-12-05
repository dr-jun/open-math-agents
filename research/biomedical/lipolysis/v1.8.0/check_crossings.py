"""Compare time integration with independent integration against negative log remaining mass."""
from math import exp
from scipy.integrate import solve_ivp


def time_field(K, L, V, k, state):
    # log(s+q/(2L)) and fractional DG share avoid dividing two depleted concentrations.
    log_u, f = state
    u = exp(log_u)
    s, q = u*(1-f), 2*L*u*f
    a, b = (1-f)/(K+s), 2*L*V*f/(1+q)
    transfer = 4*k*V*L**2*u*f**2
    log_u_dot = -(a+b)/2
    return (log_u_dot, (a-b-2*transfer)/2-f*log_u_dot)


def simulate(K, L, V, k):
    target = 48.
    def eq(t, state):
        return state[1]-.5
    def stop(t, state):
        return -state[0]-target
    stop.terminal = True
    physical = solve_ivp(lambda t,Y: time_field(K,L,V,k,Y), (0,1e5), (0.,0.),
                         events=[eq,stop], method="Radau", rtol=1e-9, atol=1e-12)
    assert physical.success and len(physical.t_events[1]) == 1
    # In phase coordinates, q/(2L u) satisfies df/d(-log u)=f+(a-b-2T)/(a+b).
    def phase(x,Y):
        f, = Y
        u = exp(-x)
        s, q = u*(1-f), 2*L*u*f
        a = s/(K+s)
        b = V*q/(1+q)
        return [f+(a-b-2*k*V*q*q)/(a+b)]
    def phase_event(x,Y):
        return Y[0]-.5
    phase_sol = solve_ivp(phase,(0,target),(0.,),method="BDF",events=phase_event,
                          rtol=1e-10,atol=1e-12,max_step=.12)
    assert phase_sol.success
    time_events = [-row[0] for row in physical.y_events[0]]
    phase_events = phase_sol.t_events[0]
    assert len(time_events) == len(phase_events)
    assert all(abs(x-y) < 2e-7 for x,y in zip(time_events,phase_events))
    return time_events


cases = [
    (1, .5, 1, 0, 1), (1,.5,1,128,1), (.2,1,2,4,1),
    (.5,1,2.8,.1,1), (.5,1,2.8,30,1), (.2,2,4,.01,0),
    (1,1,1.5,1,0), (1,1,2,1,0), (.1,20,.8,.00001,2),
    (.05,100,.31,.2,0),
]
for K,L,V,k,expected in cases:
    roots=simulate(K,L,V,k)
    assert len(roots)==expected,(K,L,V,k,roots)
    print(f"K={K:g} L={L:g} V={V:g} k={k:g}  crossings={len(roots)}  "
          f"-log(u)={','.join(f'{r:.7f}' for r in roots) or 'none through 48'}")
