"""Check the first-order reduced vector field directly against arXiv:2609.26327 Eq. (3)."""
import sympy as sp


def zero(expr):
    residual = sp.factor(expr)
    assert residual == 0, residual


B, g, d, b, k, alpha2, gamma1 = sp.symbols("B g d b k alpha2 gamma1", positive=True)
p, v, w, sigma = sp.symbols("p v w sigma", real=True)
S = B + g
epsilon = k*b
K = alpha2/d - gamma1
A = k*K
mu = -(1+b*sigma)*S*K/g**2
supply = b*(B/g + epsilon*mu)
X = g*p/S - w
Z = B*p/S + w
M = epsilon*b*X
C = epsilon*b*Z
E = epsilon*(B/g + b*(v-w))
q = d + M
binding = q*(E*M - epsilon*C)

# Original polynomial system, in the paper's time t.
Ct = binding
Mt = -binding + q*epsilon**2*(B*M*(1-M)-g*C)
Et = -binding + q*(-epsilon**2*b*E + epsilon**3*supply) + epsilon**3*(alpha2-gamma1*q)*C
pt = (Mt+Ct)/(epsilon*b)
wt = Ct/(epsilon*b) - B*pt/S
vt = Et/(epsilon*b) + wt
fp = epsilon*(-S*w - B*epsilon*b*X**2)
fw = -S*w/g + b*(v-w)*X - B*fp/S
fv = epsilon*(epsilon*mu - b*(v-w)) + epsilon**2*(alpha2/q-gamma1)*Z - B*fp/S
for original, transformed in [(pt, fp), (wt, fw), (vt, fv)]:
    zero(original - q*epsilon*transformed)

w1 = g**2*p*v/S**2
w2 = -g**3*p*v*(S*v+g*p)/S**4 + k*B*g*w1/S
graph = b*w1 + b**2*w2
# For the graph jet, expand q*field rather than a rational expression in b.
invariance = fw-graph.diff(p)*fp-graph.diff(v)*fv
residual = sp.cancel(q*invariance).subs(w, graph)
for j in range(3):
    zero(residual.diff(b, j).subs(b, 0))

cx = B*g**2/S**2
cy = g**2/S
x, y = cx*p, cy*v
c = k*B*g/S
f = x*(y**2/g+x*y/B-c*y-k*x)
h = (1+A)*x*y/B-f-A*sigma
for field, scale, lead, correct in [
    (fp, cx, -x*y, f), (fv, cy, (x-1)*(A+y), h)
]:
    raw = sp.cancel(q*field).subs(w, graph)*scale/(d*k)
    jet = sp.series(raw, b, 0, 4).removeO().expand()
    for j, want in enumerate((0, 0, lead, correct)):
        zero(jet.coeff(b, j)-want)
print("Equation (3), graph through degree 2, and both first-order reduced components verified.")
