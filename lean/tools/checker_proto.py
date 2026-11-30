"""Prototype of the Lean finite checker for Lemma 6.2 (unique centroid), variance proof v2.

Same algorithm as the planned Lean checker:
  * trees: ordered rooted trees (nested lists), edges numbered in preorder;
  * V(lengths) by the moment recursion (psi values, Faulhaber closed forms) over an arbitrary
    commutative Q-algebra, here polynomials in the edge lengths;
  * D_p = V(T) - V(T + pendant of length -1 at p), Delta(n) = (P180(n) - P180(n-1)) / 180;
  * F(mu) = Delta - sum_p mu_p D_p, substitute x_e = sum_{pairs p containing e} y_p;
  * H_c = G5_c + sum_{distinct p in c} min(G4_{c-p}, 0) |p cap supp(c-p)| / |supp(c-p)|;
  * flows: every node passes a fraction f_i in [0, 1/2] of its inflow to child edge i,
    sum f <= 1 (root inflow 1); extreme points {0, 1/2}^m with at most two halves.

Usage: python checker_proto.py KMAX [--ordered]
"""
import sys
import itertools
from fractions import Fraction as Fr
from functools import lru_cache

# ---------------------------------------------------------------- polynomials
# dict: exponent tuple -> Fraction ; NV variables fixed per tree


class P:
    __slots__ = ("d", "nv")

    def __init__(self, nv, d=None):
        self.nv = nv
        self.d = d if d is not None else {}

    @staticmethod
    def const(nv, c):
        return P(nv, {(0,) * nv: Fr(c)} if c != 0 else {})

    @staticmethod
    def var(nv, i):
        e = [0] * nv
        e[i] = 1
        return P(nv, {tuple(e): Fr(1)})

    def __add__(self, o):
        if not isinstance(o, P):
            o = P.const(self.nv, o)
        d = dict(self.d)
        for k, v in o.d.items():
            w = d.get(k, 0) + v
            if w == 0:
                d.pop(k, None)
            else:
                d[k] = w
        return P(self.nv, d)

    __radd__ = __add__

    def __neg__(self):
        return P(self.nv, {k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        if not isinstance(o, P):
            o = P.const(self.nv, o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, P):
            o = Fr(o)
            if o == 0:
                return P(self.nv)
            return P(self.nv, {k: v * o for k, v in self.d.items()})
        d = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                w = d.get(k, 0) + v1 * v2
                if w == 0:
                    d.pop(k, None)
                else:
                    d[k] = w
        return P(self.nv, d)

    __rmul__ = __mul__


def F1(l):
    return l * (l + 1) * Fr(1, 2)


def F2(l):
    return l * (l + 1) * (2 * l + 1) * Fr(1, 6)


def F3(l):
    f = F1(l)
    return f * f


def F4(l):
    return l * (l + 1) * (2 * l + 1) * (3 * l * l + 3 * l - 1) * Fr(1, 30)


# ---------------------------------------------------------------- trees
# A node is a tuple of (length, child) pairs.  Lengths are P (or numbers).


def Bsum(node):
    return sum((l + Bsum(c) for (l, c) in node), 0)


def moments(node, n):
    """(B, S1, S2) of the points strictly below `node`, psi measured from `node`."""
    B, S1, S2 = 0, 0, 0
    for (l, c) in node:
        Bi, S1i, S2i = moments(c, n)
        a = n - 2 * l - 2 * Bi - 1
        pl = a * l + l * l
        S1 = S1 + a * F1(l) + F2(l) + Bi * pl + S1i
        S2 = S2 + a * a * F2(l) + 2 * a * F3(l) + F4(l) + Bi * pl * pl + 2 * pl * S1i + S2i
        B = B + l + Bi
    return B, S1, S2


def Vgen(root):
    n = 1 + Bsum(root)
    _, S1, S2 = moments(root, n)
    return n * S2 - S1 * S1, n


def P180(n):
    return n * n * (n - 2) * (n - 1) * (n + 1) * (n + 2)


def Delta(n):
    return (P180(n) - P180(n - 1)) * Fr(1, 180)


# brute-force V for natural lengths, for testing
def brute_V(shape, lens):
    # build explicit unit tree: vertices 0.., adjacency
    adj = {0: []}
    it = iter(lens)

    def rec(node, v):
        for c in node:
            l = next(it)
            prev = v
            for _ in range(l):
                u = len(adj)
                adj[u] = [prev]
                adj[prev].append(u)
                prev = u
            rec(c, prev)

    rec(shape, 0)
    N = len(adj)
    sig = []
    for s in range(N):
        dist = {s: 0}
        st = [s]
        while st:
            x = st.pop()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    st.append(y)
        sig.append(sum(dist.values()))
    return N * sum(t * t for t in sig) - sum(sig) ** 2


# shapes: tuple of child shapes
def shapes_ordered(k):
    """ordered rooted trees with k edges"""
    if k == 0:
        yield ()
        return
    # first child subtree with j edges, rest with k-1-j edges
    for j in range(k):
        for first in shapes_ordered(j):
            for rest in shapes_ordered(k - 1 - j):
                yield (first,) + rest


def canon(s):
    return tuple(sorted(canon(c) for c in s))


def shapes_unordered(k):
    seen = set()
    for s in shapes_ordered(k):
        c = canon(s)
        if c not in seen:
            seen.add(c)
            yield c


def label(shape, vals):
    """attach lengths in preorder; returns node and list of node ids in preorder.
    node ids: 0 = root, edge i leads to node i+1."""
    it = iter(vals)

    def rec(s):
        out = []
        for c in s:
            l = next(it)
            out.append((l, rec(c)))
        return tuple(out)

    return rec(shape)


def edge_info(shape):
    """preorder edges: parent node id, child node id; node 0 root, node i+1 = bottom of edge i."""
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


def with_pendant(shape, vals, p, plen):
    """labelled tree with an extra edge of length plen appended to node p"""
    it = iter(vals)
    cnt = [0]

    def rec(s, v):
        out = []
        for c in s:
            l = next(it)
            cnt[0] += 1
            e = cnt[0]  # node id of bottom
            out.append((l, rec(c, e)))
        if v == p:
            out.append((plen, ()))
        return tuple(out)

    return rec(shape, 0)


def test_vgen():
    import random
    for k in range(1, 6):
        for s in shapes_ordered(k):
            for _ in range(3):
                lens = [random.randint(0, 3) for _ in range(k)]
                V, n = Vgen(label(s, lens))
                assert V == brute_V(s, lens), (s, lens)
    print("Vgen == brute force: ok")


# ---------------------------------------------------------------- checker


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def flow_vertices(m):
    out = [tuple([Fr(0)] * m)]
    for i in range(m):
        v = [Fr(0)] * m
        v[i] = Fr(1, 2)
        out.append(tuple(v))
    for i, j in itertools.combinations(range(m), 2):
        v = [Fr(0)] * m
        v[i] = Fr(1, 2)
        v[j] = Fr(1, 2)
        out.append(tuple(v))
    return out


def all_mus(k, par, children):
    """all extreme mu vectors on nodes 0..k"""
    nodes = list(range(k + 1))
    choices = [flow_vertices(len(children[v])) for v in nodes]
    res = []
    for combo in itertools.product(*choices):
        inflow = [Fr(0)] * (k + 1)
        inflow[0] = Fr(1)
        mu = [Fr(0)] * (k + 1)
        # nodes in preorder: parent id < child id
        for v in nodes:
            f = combo[v]
            for e, fe in zip(children[v], f):
                inflow[e + 1] = inflow[v] * fe
            mu[v] = inflow[v] * (1 - sum(f, Fr(0)))
        res.append(mu)
    return res


def coeff_y(Fx, c_pairs, k):
    """coefficient of y^c in Fx(x), x_e = sum_{p ∋ e} y_p. c_pairs: dict pair->mult"""
    plist = list(c_pairs.items())
    total = Fr(0)
    ranges = [range(m + 1) for (_, m) in plist]
    from math import factorial
    for split in itertools.product(*ranges):
        mexp = [0] * k
        a = {}
        for ((e, f), m), s in zip(plist, split):
            mexp[e] += s
            mexp[f] += m - s
            a.setdefault(e, []).append(s)
            a.setdefault(f, []).append(m - s)
        coef = Fx.get(tuple(mexp))
        if not coef:
            continue
        w = 1
        for e, lst in a.items():
            w *= factorial(mexp[e])
            for s in lst:
                w //= 1
            for s in lst:
                w = Fr(w, factorial(s))
        total += coef * w
    return total


def check_tree(shape, stats, ordered):
    k = sum(1 for _ in iter_edges(shape))
    par, children = edge_info(shape)
    nv = k + 1
    xs = [P.var(nv, i) for i in range(k)]
    V0, n = Vgen(label(shape, xs))
    Dl = Delta(n)
    Dp = []
    for p in range(k + 1):
        Vp, _ = Vgen(with_pendant(shape, xs, p, -1))
        Dp.append(V0 - Vp)
    # drop the dummy variable index k (unused)
    def strip(poly):
        return {e[:k]: v for e, v in poly.d.items()}
    Dl_s = strip(Dl)
    Dp_s = [strip(d) for d in Dp]
    # sanity: low degrees cancel
    for p in range(k + 1):
        for e, v in Dp_s[p].items():
            dg = sum(e)
            if dg <= 3 or dg >= 6:
                assert Dl_s.get(e, 0) == v, ("low/high degree mismatch", shape, p, e)
    mus = all_mus(k, par, children)
    root_kids = children[0]
    # branch of each edge = root child edge ancestor
    anc = [None] * k
    for e in range(k):
        v = par[e]
        anc[e] = e if v == 0 else anc[v - 1]
    neg = 0
    nmono = 0
    zero = 0
    for part in set_partitions(root_kids):
        if len(part) < 2:
            continue
        cls = {}
        for i, blk in enumerate(part):
            for e in blk:
                cls[e] = i
        br = [cls[anc[e]] for e in range(k)]
        pairs = [(e, f) for e, f in itertools.combinations(range(k), 2) if br[e] != br[f]]
        stats["configs"] += 1
        cache4 = {}

        def G(cdict):
            key = tuple(sorted(cdict.items()))
            if key in cache4:
                return cache4[key]
            g0 = coeff_y(Dl_s, cdict, k)
            gp = [coeff_y(Dp_s[p], cdict, k) for p in range(k + 1)]
            cache4[key] = (g0, gp)
            return cache4[key]

        for c in itertools.combinations_with_replacement(pairs, 5):
            sup = set()
            for (e, f) in c:
                sup.add(e)
                sup.add(f)
            if len(sup) != k:
                continue
            cd = {}
            for p in c:
                cd[p] = cd.get(p, 0) + 1
            nmono += 1
            g5 = G(cd)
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
                if w == 0:
                    continue
                terms.append((w, G(b)))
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
                neg += 1
                print("NEGATIVE", shape, part, c, mn)
            elif mn == 0:
                zero += 1
    stats["monos"] += nmono
    stats["neg"] += neg
    stats["zero"] += zero


def iter_edges(shape):
    for c in shape:
        yield 1
        yield from iter_edges(c)


if __name__ == "__main__":
    import time
    test_vgen()
    kmax = int(sys.argv[1])
    ordered = "--ordered" in sys.argv
    for k in range(2, kmax + 1):
        t = time.time()
        stats = {"configs": 0, "monos": 0, "neg": 0, "zero": 0}
        gen = shapes_ordered(k) if ordered else shapes_unordered(k)
        ntree = 0
        for s in gen:
            ntree += 1
            check_tree(s, stats, ordered)
        print(f"k={k} trees={ntree} configs={stats['configs']} monomials={stats['monos']} "
              f"neg={stats['neg']} zero={stats['zero']} time={time.time()-t:.1f}s", flush=True)
