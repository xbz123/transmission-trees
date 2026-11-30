"""Fast prototype of the Lean checker (Lemma 6.2, unique centroid).

Differences from checker_proto.py (same mathematics):
  * x-coefficients by locality: coeff_m(F_{T_S}) = coeff_m(F_{T_R}) with R = supp(m), computed
    on the contraction T_R (<= 5 edges) with the pushed-forward mass; polynomials are only
    ever built for trees with <= 5 edges (+ the pendant);
  * y-coefficients by the split formula
        G_c = sum_a w(a) F_{m(a)},  w(a) = prod_e m_e! / prod_p a_p! (c_p - a_p)!;
  * flow minimum: decoupled DP lower bound, exact enumeration of extreme flows only if needed.

Usage: python checker_fast.py KMIN KMAX [--ordered] [--compare]
"""
import sys
import itertools
from fractions import Fraction as Fr
from math import factorial
from checker_proto import P, Vgen, Delta, shapes_ordered, shapes_unordered, flow_vertices

# ------------------------------------------------------------------ shapes
# shape = tuple of child shapes (ordered). Edges in preorder; node 0 root, node e+1 bottom of e.


def edge_info(shape):
    par = []
    children = {0: []}

    def rec(s, v):
        for c in s:
            e = len(par)
            par.append(v)
            children[v].append(e)
            children[e + 1] = []
            rec(c, e + 1)

    rec(shape, 0)
    return par, children


def contract(shape, R):
    """contract all edges not in R (set of preorder edge ids).
    returns (U, cl, emap): U ordered shape, cl[node of shape] = node of U,
    emap[e] = edge id of U for e in R."""
    cnt = [0]  # edge counter in shape
    ucnt = [0]  # edge counter in U
    cl = {0: 0}
    emap = {}

    def rec(s, unode):
        out = []
        for c in s:
            e = cnt[0]
            cnt[0] += 1
            if e in R:
                ue = ucnt[0]
                ucnt[0] += 1
                emap[e] = ue
                cl[e + 1] = ue + 1
                out.append(rec(c, ue + 1))
            else:
                cl[e + 1] = unode
                out.extend(rec(c, unode))
        return tuple(out)

    U = rec(shape, 0)
    return U, cl, emap


def with_pendant(shape, xs, p, plen):
    it = iter(xs)
    cnt = [0]

    def rec(s, v):
        out = []
        for c in s:
            l = next(it)
            cnt[0] += 1
            e = cnt[0]
            out.append((l, rec(c, e)))
        if v == p:
            out.append((plen, ()))
        return tuple(out)

    return rec(shape, 0)


DTAB = {}


def dtable(U):
    """for shape U with r edges: list over nodes q of dict monomial->coeff of D_q (full x-support
    monomials only are used later, but we keep all)."""
    if U in DTAB:
        return DTAB[U]
    r = len(edge_info(U)[0])
    nv = max(r, 1)
    xs = [P.var(nv, i) for i in range(r)]
    V0, _ = Vgen(with_pendant(U, xs, -1, 0))
    res = []
    for q in range(r + 1):
        Vq, _ = Vgen(with_pendant(U, xs, q, -1))
        d = (V0 - Vq).d
        res.append({e[:r]: v for e, v in d.items()})
    DTAB[U] = res
    return res


DELTAB = {}


def delta_coeff(mexp):
    """coefficient of x^m in Delta(1 + sum_{e in supp m} x_e); depends only on sorted exps"""
    key = tuple(sorted(x for x in mexp if x))
    if key in DELTAB:
        return DELTAB[key]
    r = len(key)
    nv = max(r, 1)
    n = 1 + sum((P.var(nv, i) for i in range(r)), P.const(nv, 0))
    D = Delta(n)
    v = D.d.get(tuple(key) + (0,) * (nv - r), Fr(0)) if r else D.d.get((0,) * nv, Fr(0))
    DELTAB[key] = v
    return v


class Cfg:
    def __init__(self, shape):
        self.shape = shape
        self.par, self.children = edge_info(shape)
        self.k = len(self.par)
        self.ccache = {}
        self.fcache = {}

    def xcoeff(self, mexp):
        """x-coefficient of F as (const, vector over nodes): F_m = const - sum_p mu_p vec[p]"""
        key = tuple(mexp)
        if key in self.fcache:
            return self.fcache[key]
        R = frozenset(e for e in range(self.k) if mexp[e])
        if R not in self.ccache:
            self.ccache[R] = contract(self.shape, R)
        U, cl, emap = self.ccache[R]
        r = len(R)
        um = [0] * r
        for e in R:
            um[emap[e]] = mexp[e]
        tab = dtable(U)
        um = tuple(um)
        vec = [tab[cl[p]].get(um, Fr(0)) for p in range(self.k + 1)]
        res = (delta_coeff(mexp), vec)
        self.fcache[key] = res
        return res

    def ycoeff(self, cd):
        """y-coefficient for pair multiset cd (dict pair->mult): (const, vec)"""
        plist = list(cd.items())
        k = self.k
        const = Fr(0)
        vec = [Fr(0)] * (k + 1)
        for split in itertools.product(*[range(m + 1) for (_, m) in plist]):
            mexp = [0] * k
            den = 1
            for ((e, f), m), s in zip(plist, split):
                mexp[e] += s
                mexp[f] += m - s
                den *= factorial(s) * factorial(m - s)
            num = 1
            for x in mexp:
                num *= factorial(x)
            w = Fr(num, den)
            c0, v = self.xcoeff(mexp)
            if c0:
                const += w * c0
            for p in range(k + 1):
                if v[p]:
                    vec[p] += w * v[p]
        return const, vec


def dp_min(cfg, const, vec):
    """min over the relaxed flow class of const - sum_p mu_p vec[p]"""
    a = [-x for x in vec]
    val = [None] * (cfg.k + 1)
    for v in range(cfg.k, -1, -1):  # children have larger ids
        cs = [val[e + 1] - a[v] for e in cfg.children[v]]
        best = Fr(0)
        for i in range(len(cs)):
            best = min(best, cs[i] / 2)
            for j in range(i + 1, len(cs)):
                best = min(best, (cs[i] + cs[j]) / 2)
        val[v] = a[v] + best
    return const + val[0]


def all_mus(cfg):
    k = cfg.k
    choices = [flow_vertices(len(cfg.children[v])) for v in range(k + 1)]
    out = []
    for combo in itertools.product(*choices):
        inflow = [Fr(0)] * (k + 1)
        inflow[0] = Fr(1)
        mu = [Fr(0)] * (k + 1)
        for v in range(k + 1):
            f = combo[v]
            for e, fe in zip(cfg.children[v], f):
                inflow[e + 1] = inflow[v] * fe
            mu[v] = inflow[v] * (1 - sum(f, Fr(0)))
        out.append(mu)
    return out


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def check_shape(shape, stats, verbose=False):
    cfg = Cfg(shape)
    k = cfg.k
    anc = [None] * k
    for e in range(k):
        v = cfg.par[e]
        anc[e] = e if v == 0 else anc[v - 1]
    mus = None
    for part in set_partitions(cfg.children[0]):
        if len(part) < 2:
            continue
        cls = {}
        for i, blk in enumerate(part):
            for e in blk:
                cls[e] = i
        br = [cls[anc[e]] for e in range(k)]
        pairs = [(e, f) for e, f in itertools.combinations(range(k), 2) if br[e] != br[f]]
        stats["configs"] += 1
        ycache = {}

        def Y(cd):
            key = tuple(sorted(cd.items()))
            if key not in ycache:
                ycache[key] = cfg.ycoeff(cd)
            return ycache[key]

        for c in itertools.combinations_with_replacement(pairs, 5):
            sup = set()
            for (e, f) in c:
                sup.add(e)
                sup.add(f)
            if len(sup) != k:
                continue
            stats["monos"] += 1
            cd = {}
            for p in c:
                cd[p] = cd.get(p, 0) + 1
            g5 = Y(cd)
            terms = []
            for p in cd:
                b = dict(cd)
                b[p] -= 1
                if b[p] == 0:
                    del b[p]
                supb = set()
                for (e, f) in b:
                    supb.add(e)
                    supb.add(f)
                w = Fr(len(supb & set(p)), len(supb))
                if w:
                    terms.append((w, Y(b)))
            lb = dp_min(cfg, *g5) + sum(w * min(dp_min(cfg, *g), 0) for w, g in terms)
            if lb >= 0:
                if lb == 0:
                    stats["zero_lb"] += 1
                continue
            stats["coupled"] += 1
            if mus is None:
                mus = all_mus(cfg)
            mn = None
            for mu in mus:
                h = g5[0] - sum(m * g for m, g in zip(mu, g5[1]))
                for w, (b0, bp) in terms:
                    v = b0 - sum(m * g for m, g in zip(mu, bp))
                    if v < 0:
                        h += w * v
                if mn is None or h < mn:
                    mn = h
            if mn < 0:
                stats["neg"] += 1
                print("NEGATIVE", shape, part, c, mn, flush=True)
            elif mn == 0:
                stats["zero"] += 1


if __name__ == "__main__":
    import time
    kmin, kmax = int(sys.argv[1]), int(sys.argv[2])
    ordered = "--ordered" in sys.argv
    for k in range(kmin, kmax + 1):
        t = time.time()
        stats = dict(configs=0, monos=0, neg=0, coupled=0, zero=0, zero_lb=0)
        ntree = 0
        for s in (shapes_ordered(k) if ordered else shapes_unordered(k)):
            ntree += 1
            check_shape(s, stats)
        print(f"k={k} trees={ntree} " + " ".join(f"{a}={b}" for a, b in stats.items()) +
              f" time={time.time()-t:.1f}s", flush=True)
