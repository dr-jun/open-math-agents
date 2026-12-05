"""Independent one-cycle quadratures and first returns of the full three-variable equations."""
from math import exp, expm1, log
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

B, g, d, alpha2, gamma1 = .9, .5505, .04038, .6225, .8555
k = .002/.206
K = alpha2/d-gamma1
A = k*K
S = B+g
c = k*B*g/S
ell = A/g+c-k*(1+1/A)
v_minus_u = 1/B-1/g
sigma0 = -ell
sigmaH = -ell-A*v_minus_u
sigma = (sigma0+sigmaH)/2


def energy(log_x, log_z):
    return expm1(log_x)-log_x + A*(expm1(log_z)-log_z)


def original_crossing(t, state):
    return state[1]


original_crossing.direction = 1
original_crossing.terminal = 2


def leading_cycle(level):
    log_x = brentq(lambda s: energy(s, 0)-level, 0, 10)
    def field(t, state):
        u, v = state[:2]
        x, z = exp(u), A*exp(v)
        y = z-A
        first_x = x*(y*y/g+x*y/B-c*y-k*x)
        first_z = (1+A)*x*y/B-first_x-A*sigma
        raw = (1-1/x)*first_x + (1-A/z)*first_z
        return (-y, x-1, raw, y*y, y*y/z)
    sol = solve_ivp(field, (0, 200), (log_x, 0, 0, 0, 0), method="DOP853",
                    rtol=3e-12, atol=3e-14, max_step=.15, events=original_crossing)
    assert sol.success and len(sol.t_events[0]) == 2
    u, v, raw, J, I = sol.y_events[0][-1]
    expected = v_minus_u*J+(sigma+ell)*I
    assert abs(energy(u, v)-level) < 2e-10
    assert abs(raw-expected) < 5e-9*max(I,1)
    return sol.t_events[0][-1], raw, J/I


def areas(level):
    def ends(H):
        left = brentq(lambda t: expm1(t)-t-H, -2-H, 0)
        right = brentq(lambda t: expm1(t)-t-H, 0, 2+log(1+H))
        return left, right
    left, right = ends(level)
    def section(u, weighted):
        v_low, v_high = ends(max(0., (level-expm1(u)+u)/A))
        return exp(-v_low)-exp(-v_high) if weighted else v_high-v_low
    return tuple(quad(section, left, right, args=(weighted,), epsabs=2e-10, epsrel=2e-10)[0]
                 for weighted in (False, True))


def full_map(level, b, period, w_start=0.):
    # p,v,w are exactly the invertible affine coordinates of Eq. (3).
    e = k*b
    cx, cy = B*g*g/(S*S), g*g/S
    p = exp(brentq(lambda s: energy(s, 0)-level, 0, 10))/cx
    # y=0 at the initial upward crossing; w1=w2=0 there.
    mu = -(1+b*sigma)*S*K/(g*g)
    def field(t, state):
        p, v, w = state
        X = g*p/S-w
        Z = B*p/S+w
        q = d+e*b*X
        fp = e*(-S*w-B*e*b*X*X)
        fw = -(S/g)*w+b*(v-w)*X-B*fp/S
        fv = e*(e*mu-b*(v-w))+e*e*(alpha2/q-gamma1)*Z-B*fp/S
        scale = q/(d*k*b*b)
        return scale*fp, scale*fv, scale*fw
    sol = solve_ivp(field, (0, 1.6*period), (p,0.,w_start), method="Radau",
                    rtol=1e-10, atol=(3e-12,3e-12,1e-15), events=original_crossing)
    assert sol.success and len(sol.t_events[0]) == 2
    p, v, w = sol.y_events[0][-1]
    return (energy(log(cx*p), log(1+cy*v/A))-level)/b, w


if __name__ == "__main__":
    print(f"A={A:.10f}, sigma0={sigma0:.10f}, sigmaH={sigmaH:.10f}, test sigma={sigma:.10f}")
    previous = A
    for level in (.02, .08, .2, .4, .8, 1.2):
        period, raw, ratio = leading_cycle(level)
        area, weighted_area = areas(level)
        assert abs(ratio-A*area/weighted_area) < 3e-9
        assert abs(raw-(v_minus_u*A*area+(sigma+ell)*weighted_area)) < 2e-7*max(1,abs(raw))
        assert 0 < ratio < previous
        previous = ratio
        print(f"h={level:.2f}  T={period:.6f}  J/I={ratio:.9f}  M={raw:+.9f}")
    root = brentq(lambda h: leading_cycle(h)[1], .02, 1.2)
    print(f"first-order selected energy h={root:.8f}")
    for level in (.08,.4):
        period, raw, _ = leading_cycle(level)
        estimates = [full_map(level,b,period)[0] for b in (.0005,.00025,.000125)]
        errors = [abs(n-raw) for n in estimates]
        assert all(0 < new < .65*old for old,new in zip(errors,errors[1:]))
        assert errors[-1] < .01*max(.05,abs(raw))
        print(f"h={level:.2f} full Eq. (3) ΔH/b = {estimates}, limit {raw:+.9f}")


    # The w coordinate contracts strongly transverse to the slow surface.
    # Iterate its section map at a fixed energy, then solve the scalar displacement.
    last_error = float("inf")
    for b in (.001, .0005, .00025):
        def section(h):
            w = 0.
            for _ in range(3):
                _, w = full_map(h,b,20.,w)
            delta, w_end = full_map(h,b,20.,w)
            return delta, w_end - w

        h = brentq(lambda h: section(h)[0], .15, .21, xtol=1e-10)
        scaled_energy_error, fast_error = section(h)
        print(f"full section b={b:g}: h={h:.8f}, |ΔH/b|={abs(scaled_energy_error):.2g}, "
              f"|Δw|={abs(fast_error):.2g}", flush=True)
        assert abs(scaled_energy_error) < 2e-8 and abs(fast_error) < 2e-14
        assert abs(h-root) < .65*last_error
        last_error = abs(h-root)
