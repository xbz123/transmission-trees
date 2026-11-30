"""Closed forms (via sympy) of the range sums used in TV/Sums.lean; prints Lean-syntax polynomials."""
import sympy as sp
j, t, i, m, N, a, b = sp.symbols('j t i m N a b', integer=True)
A = lambda M, x: x*(x+1) + (M-1-x)*(M-x)
def S(f, var=j):
    return sp.factor(sp.expand(sp.summation(f, (var, 0, t-1))))
def lean(e):
    return str(sp.expand(e)).replace('**', '^')
forms = {
 'P1': A(N, j), 'P2': A(N, j)**2,
 'L1': A(m, j) + 2 + 2*(i-j), 'L2': (A(m, j) + 2 + 2*(i-j))**2,
 'R1': A(m, i+j) + 2 + 2*j, 'R2': (A(m, i+j) + 2 + 2*j)**2,
}
G = {}
for k, f in forms.items():
    G[k] = S(f); print(k, ':=', lean(G[k]))
# sanity: path V
P1 = G['P1'].subs(t, N); P2 = G['P2'].subs(t, N)
fourV = N*P2 - P1**2
print('path 180V == P180:', sp.expand(180*fourV/4 - N**2*(N-2)*(N-1)*(N+1)*(N+2)) == 0)
# spider: m = a+b+1, i = a, N = m+1
sub = {m: a+b+1, i: a}
L1 = G['L1'].subs(t, i).subs(sub); L2 = G['L2'].subs(t, i).subs(sub)
R1 = G['R1'].subs(t, m-i).subs(sub); R2 = G['R2'].subs(t, m-i).subs(sub)
Nn = a+b+2
z2 = (2*m + A(m, i)).subs(sub)
S1 = L1 + R1 + z2; S2 = L2 + R2 + z2**2
V = (Nn*S2 - S1**2)/4
P180 = Nn**2*(Nn-2)*(Nn-1)*(Nn+1)*(Nn+2)
print('spider 180(VP - VT) =', sp.factor(sp.expand(P180 - 180*V)))
print('target  =', sp.factor(60*a*b*((a+b)*(a-b)**2 + a**2 + b**2 + 6*a*b + 4)))
