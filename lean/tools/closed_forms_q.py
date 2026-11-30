"""Closed forms of the sigma-level range sums for Transmission/Variance/{Path,Spider}.lean (Lean ℚ syntax)."""
import sympy as sp
j, t, i, m, N = sp.symbols('j t i m N')
s = lambda M, x: (x*(x+1) + (M-1-x)*(M-x))/2
forms = {
 'pS1': s(N, j), 'pS2': s(N, j)**2,
 'lS1': s(m, j) + 1 + (i-j), 'lS2': (s(m, j) + 1 + (i-j))**2,
 'rS1': s(m, i+j) + 1 + j, 'rS2': (s(m, i+j) + 1 + j)**2,
}
def lean(e):
    e = sp.expand(e)
    terms = []
    for mon, c in e.as_coefficients_dict().items():
        terms.append((c, mon))
    out = str(e).replace('**', '^')
    return out
for k, f in forms.items():
    G = sp.expand(sp.summation(sp.expand(f), (j, 0, t-1)))
    print(k, '|', str(sp.expand(f)).replace('**','^'), '|', lean(G))
