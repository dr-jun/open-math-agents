"""Compare the limiting mass profile against the full time-dependent lipid model."""
from math import log
from scipy.integrate import solve_ivp, quad


def profile(K, L, V, start):
    def rhs(z, state):
        y = state[0]
        return [-2*L + 4*L*K*V*(y+y*y)/(z + (K*V-1/(2*L))*y)]
    orbit = solve_ivp(rhs, (start, 1.), [0.], method="DOP853", rtol=2e-11,
                      atol=2e-13, dense_output=True)
    assert orbit.success
    return lambda z: orbit.sol(z)[0]


def full(K, L, V, k):
    def velocity(t, state):
        s, q, f = state
        a = s/(K+s)
        b = V*q/(1+q)
        u = V*k*q*q
        return [-a+u, L*(a-b-2*u), a+b]
    def measure(m):
        def event(t, state):
            return state[0]+state[1]/(2*L)-m/k
        event.direction = -1
        event.terminal = m == 1
        return event
    sol = solve_ivp(velocity, (0, 200*(1+K)*(1+log(k))), [1.,0.,0.],
                    method="Radau", events=[measure(4),measure(1)],
                    atol=1e-14, rtol=1e-10)
    assert sol.success and all(len(times)==1 for times in sol.t_events)
    for m, states in zip([4,1],sol.y_events):
        assert abs(1-states[0,2]/2-m/k)<2e-11
    return [(t[0],state[0,0],state[0,1]) for t,state in zip(sol.t_events,sol.y_events)]


def check(K,L,V):
    w=profile(K,L,V,512)
    coarse=profile(K,L,V,256)
    for z in (1.,2.,4.):
        assert abs(w(z)-coarse(z))<1e-9
    def inv_speed(z):
        return 2/((z-w(z)/(2*L))/K+V*w(z))
    passage=quad(inv_speed,1,4,epsabs=2e-11)[0]
    last=None
    for k in (128,512,2048,8192):
        (t4,s4,q4),(t,s,q)=full(K,L,V,k)
        err_q=abs(q-w(1)/k)
        err_s=abs(s-(1-w(1)/(2*L))/k)
        assert abs(err_q-2*L*err_s)<1e-12
        if last is not None:
            # Fourfold rate increase, close to sixteenfold decrease in the physical error.
            assert 12 < last/err_q < 20
        last=err_q
        interval_error=abs(t-t4-passage)
        assert interval_error<20/k
        if 2*L*K*V==1:
            assert abs((t-2*K*log(k))-2)<3/k**(1/3)
        print(f"K={K:g} L={L:g} V={V:g} k={k}: scaled TG={k*s:.9f}, "
              f"DG={k*q:.9f}, limiting DG={w(1):.9f}, k^2 |q-w/k|={k*k*err_q:.8f}, "
              f"t1-t4={t-t4:.8f}, limit={passage:.8f}, t1-2K log k={t-2*K*log(k):.8f}")


for parameters in ((1.,1.,1.),(1.,1.,.5),(.4,1.6,2.3),(1.8,.6,.3)):
    check(*parameters)
