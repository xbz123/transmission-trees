// Fast exact prototype of the Lean checker for Lemma 6.2 (unique centroid), variance proof v2.
// Same algorithm as ../checker_fast.py, integer arithmetic throughout:
//   * x-coefficients of F by locality on contractions with <= 5 edges (V900 = 900 V, integers);
//   * y-coefficients by the split formula;
//   * decoupled DP lower bound over the relaxed flow class (values scaled by 2^10, exact);
//   * absorption weights scaled by 2520.
// Usage: rcheck KMIN KMAX [ordered]
use std::collections::HashMap;

// ------------------------------------------------------------------ polynomials
const NV: usize = 6;
type Mono = [u8; NV];

#[derive(Clone, Default)]
struct Poly {
    t: HashMap<Mono, i128>,
}

impl Poly {
    fn c(v: i128) -> Poly {
        let mut p = Poly::default();
        if v != 0 {
            p.t.insert([0; NV], v);
        }
        p
    }
    fn var(i: usize) -> Poly {
        let mut m = [0u8; NV];
        m[i] = 1;
        let mut p = Poly::default();
        p.t.insert(m, 1);
        p
    }
    fn add(&self, o: &Poly) -> Poly {
        let mut r = self.clone();
        for (k, v) in &o.t {
            let e = r.t.entry(*k).or_insert(0);
            *e += v;
            if *e == 0 {
                r.t.remove(k);
            }
        }
        r
    }
    fn scale(&self, s: i128) -> Poly {
        if s == 0 {
            return Poly::default();
        }
        Poly { t: self.t.iter().map(|(k, v)| (*k, v * s)).collect() }
    }
    fn sub(&self, o: &Poly) -> Poly {
        self.add(&o.scale(-1))
    }
    fn mul(&self, o: &Poly) -> Poly {
        let mut r: HashMap<Mono, i128> = HashMap::new();
        for (k1, v1) in &self.t {
            for (k2, v2) in &o.t {
                let mut k = [0u8; NV];
                for i in 0..NV {
                    k[i] = k1[i] + k2[i];
                }
                *r.entry(k).or_insert(0) += v1 * v2;
            }
        }
        r.retain(|_, v| *v != 0);
        Poly { t: r }
    }
    fn addc(&self, v: i128) -> Poly {
        self.add(&Poly::c(v))
    }
}

fn c1(n: &Poly, l: &Poly, b: &Poly, t1: &Poly) -> Poly {
    let a = n.sub(&l.scale(2)).sub(&b.scale(2)).addc(-1);
    let ll1 = l.mul(&l.addc(1));
    let e2 = ll1.mul(&l.scale(2).addc(1));
    let psi = a.mul(l).add(&l.mul(l));
    a.mul(&ll1).scale(3).add(&e2).add(&b.mul(&psi).scale(6)).add(t1)
}

fn c2(n: &Poly, l: &Poly, b: &Poly, t1: &Poly, t2: &Poly) -> Poly {
    let a = n.sub(&l.scale(2)).sub(&b.scale(2)).addc(-1);
    let ll1 = l.mul(&l.addc(1));
    let e2 = ll1.mul(&l.scale(2).addc(1));
    let psi = a.mul(l).add(&l.mul(l));
    let q = l.mul(l).scale(3).add(&l.scale(3)).addc(-1);
    a.mul(&a).mul(&e2).scale(5)
        .add(&a.mul(&ll1).mul(&ll1).scale(15))
        .add(&e2.mul(&q))
        .add(&b.mul(&psi).mul(&psi).scale(30))
        .add(&psi.mul(t1).scale(10))
        .add(t2)
}

// tree given by children lists, edge labels per child node (node v>0 has label lab[v])
fn bsum(v: usize, ch: &Vec<Vec<usize>>, lab: &Vec<Poly>) -> Poly {
    let mut s = Poly::default();
    for &w in &ch[v] {
        s = s.add(&lab[w]).add(&bsum(w, ch, lab));
    }
    s
}

fn moms(v: usize, ch: &Vec<Vec<usize>>, lab: &Vec<Poly>, n: &Poly) -> (Poly, Poly, Poly) {
    let (mut b, mut m1, mut m2) = (Poly::default(), Poly::default(), Poly::default());
    for &w in &ch[v] {
        let (bw, t1, t2) = moms(w, ch, lab, n);
        m1 = m1.add(&c1(n, &lab[w], &bw, &t1));
        m2 = m2.add(&c2(n, &lab[w], &bw, &t1, &t2));
        b = b.add(&lab[w]).add(&bw);
    }
    (b, m1, m2)
}

fn v900(ch: &Vec<Vec<usize>>, lab: &Vec<Poly>) -> Poly {
    let n = bsum(0, ch, lab).addc(1);
    let (_, m1, m2) = moms(0, ch, lab, &n);
    n.mul(&m2).scale(30).sub(&m1.mul(&m1).scale(25))
}

// ------------------------------------------------------------------ D tables
// shape: parent array par[e] (edge e leads to node e+1)
struct DTab {
    // per node q: full-support monomial (exps over r edges) -> coefficient
    d: Vec<HashMap<Vec<u8>, i128>>,
}

fn children_of(par: &[u8], extra: Option<usize>) -> Vec<Vec<usize>> {
    let r = par.len();
    let mut ch = vec![Vec::new(); r + 1 + extra.is_some() as usize];
    for e in 0..r {
        ch[par[e] as usize].push(e + 1);
    }
    if let Some(q) = extra {
        ch[q].push(r + 1);
    }
    ch
}

fn make_dtab(par: &[u8]) -> DTab {
    make_dtab_c(par, false)
}

// central = true: edge 0 is the central edge g-h of a bicentroid, length 1 (not a variable);
// the variables are the edges 1..r (exponent vectors of length r-1).
fn make_dtab_c(par: &[u8], central: bool) -> DTab {
    let r = par.len();
    let mut lab: Vec<Poly> = vec![Poly::default()];
    for e in 0..r {
        if central && e == 0 {
            lab.push(Poly::c(1));
        } else {
            lab.push(Poly::var(if central { e - 1 } else { e }));
        }
    }
    let nvar = if central { r - 1 } else { r };
    let v0 = v900(&children_of(par, None), &lab);
    let mut d = Vec::new();
    let mut labp = lab.clone();
    labp.push(Poly::c(-1));
    for q in 0..=r {
        let vq = v900(&children_of(par, Some(q)), &labp);
        let dq = v0.sub(&vq);
        let mut h = HashMap::new();
        for (m, c) in &dq.t {
            if (0..nvar).all(|i| m[i] >= 1) && (nvar..NV).all(|i| m[i] == 0) {
                h.insert(m[..nvar].to_vec(), *c);
            }
        }
        d.push(h);
    }
    DTab { d }
}

// delta_j: Delta900(1+s) = 5 (P180(1+s) - P180(s)) = sum_j delta_j s^j
fn delta_coeffs() -> Vec<i128> {
    delta_coeffs_off(1)
}

// Delta900(off + s) = 5 (P180(off + s) - P180(off - 1 + s)) = sum_j delta_j s^j
fn delta_coeffs_off(off: i128) -> Vec<i128> {
    // univariate polys as Vec<i128>
    fn mulp(a: &Vec<i128>, b: &Vec<i128>) -> Vec<i128> {
        let mut r = vec![0; a.len() + b.len() - 1];
        for i in 0..a.len() {
            for j in 0..b.len() {
                r[i + j] += a[i] * b[j];
            }
        }
        r
    }
    let p180 = |c: i128| -> Vec<i128> {
        // N = s + c
        let lin = |k: i128| vec![c + k, 1];
        let mut p = mulp(&lin(0), &lin(0));
        for k in [-2, -1, 1, 2] {
            p = mulp(&p, &lin(k));
        }
        p
    };
    let a = p180(off);
    let b = p180(off - 1);
    (0..a.len()).map(|i| 5 * (a[i] - b[i])).collect()
}

fn fact(n: u32) -> i128 {
    (1..=n as i128).product::<i128>().max(1)
}

// ------------------------------------------------------------------ shapes
fn gen_shapes(k: usize, ordered: bool) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut par = Vec::new();
    let mut stack = vec![0usize]; // rightmost path
    fn rec(k: usize, par: &mut Vec<u8>, stack: &mut Vec<usize>, out: &mut Vec<Vec<u8>>) {
        if par.len() == k {
            out.push(par.clone());
            return;
        }
        let node = par.len() + 1;
        for depth in 0..stack.len() {
            let p = stack[depth];
            let saved: Vec<usize> = stack[depth + 1..].to_vec();
            stack.truncate(depth + 1);
            par.push(p as u8);
            stack.push(node);
            rec(k, par, stack, out);
            stack.pop();
            par.pop();
            stack.extend(saved);
        }
    }
    rec(k, &mut par, &mut stack, &mut out);
    if ordered {
        return out;
    }
    out.into_iter().filter(|p| is_canonical(p)).collect()
}

fn canon(v: usize, ch: &Vec<Vec<usize>>) -> String {
    let mut cs: Vec<String> = ch[v].iter().map(|&w| canon(w, ch)).collect();
    cs.sort();
    format!("({})", cs.concat())
}

fn is_canonical(par: &[u8]) -> bool {
    let ch = children_of(par, None);
    for v in 0..ch.len() {
        let cs: Vec<String> = ch[v].iter().map(|&w| canon(w, &ch)).collect();
        for i in 1..cs.len() {
            if cs[i - 1] > cs[i] {
                return false;
            }
        }
    }
    true
}

// ------------------------------------------------------------------ per configuration
struct Cfg<'a> {
    k: usize,
    par: &'a [u8],
    ch: Vec<Vec<usize>>,
    dtabs: &'a mut HashMap<Vec<u8>, DTab>,
    delta: &'a Vec<i128>,
    ccache: HashMap<u32, (Vec<u8>, Vec<usize>, Vec<usize>)>,
    xcache: HashMap<Vec<u8>, (i128, Vec<i128>)>,
}

impl<'a> Cfg<'a> {
    fn contract(&mut self, mask: u32) -> (Vec<u8>, Vec<usize>, Vec<usize>) {
        if let Some(v) = self.ccache.get(&mask) {
            return v.clone();
        }
        let k = self.k;
        let mut cl = vec![0usize; k + 1];
        let mut emap = vec![usize::MAX; k];
        let mut upar = Vec::new();
        for e in 0..k {
            let pnode = cl[self.par[e] as usize];
            if mask >> e & 1 == 1 {
                emap[e] = upar.len();
                upar.push(pnode as u8);
                cl[e + 1] = upar.len();
            } else {
                cl[e + 1] = pnode;
            }
        }
        let res = (upar, cl, emap);
        self.ccache.insert(mask, res.clone());
        res
    }

    fn xcoeff(&mut self, m: &Vec<u8>) -> (i128, Vec<i128>) {
        if let Some(v) = self.xcache.get(m) {
            return v.clone();
        }
        let k = self.k;
        let mut mask = 0u32;
        let mut deg = 0u32;
        let mut den = 1i128;
        for e in 0..k {
            if m[e] > 0 {
                mask |= 1 << e;
            }
            deg += m[e] as u32;
            den *= fact(m[e] as u32);
        }
        let dl = self.delta[deg as usize] * fact(deg) / den;
        let (upar, cl, emap) = self.contract(mask);
        let mut um = vec![0u8; upar.len()];
        for e in 0..k {
            if m[e] > 0 {
                um[emap[e]] = m[e];
            }
        }
        if !self.dtabs.contains_key(&upar) {
            let t = make_dtab(&upar);
            self.dtabs.insert(upar.clone(), t);
        }
        let tab = &self.dtabs[&upar];
        let vec: Vec<i128> = (0..=k).map(|p| *tab.d[cl[p]].get(&um).unwrap_or(&0)).collect();
        let res = (dl, vec);
        self.xcache.insert(m.clone(), res.clone());
        res
    }

    // c: list of (pair (e,f), mult)
    fn ycoeff(&mut self, c: &Vec<((usize, usize), u8)>) -> (i128, Vec<i128>) {
        let k = self.k;
        let mut cst = 0i128;
        let mut vec = vec![0i128; k + 1];
        let nsplit: usize = c.iter().map(|&(_, m)| m as usize + 1).product();
        for code in 0..nsplit {
            let mut x = code;
            let mut mexp = vec![0u8; k];
            let mut den = 1i128;
            for &((e, f), mu) in c {
                let s = (x % (mu as usize + 1)) as u8;
                x /= mu as usize + 1;
                mexp[e] += s;
                mexp[f] += mu - s;
                den *= fact(s as u32) * fact((mu - s) as u32);
            }
            let num: i128 = mexp.iter().map(|&v| fact(v as u32)).product();
            let w = num / den;
            let (c0, v) = self.xcoeff(&mexp);
            cst += w * c0;
            for p in 0..=k {
                vec[p] += w * v[p];
            }
        }
        (cst, vec)
    }

    // min over relaxed flows of const - sum mu_p vec_p, scaled by 1024
    fn dp(&self, g: &(i128, Vec<i128>)) -> i128 {
        let k = self.k;
        let a: Vec<i128> = g.1.iter().map(|v| -v * 1024).collect();
        let mut val = vec![0i128; k + 1];
        for v in (0..=k).rev() {
            let cs: Vec<i128> = self.ch[v].iter().map(|&w| val[w] - a[v]).collect();
            let mut best = 0i128;
            for i in 0..cs.len() {
                debug_assert!(cs[i] % 2 == 0);
                best = best.min(cs[i] / 2);
                for j in i + 1..cs.len() {
                    best = best.min((cs[i] + cs[j]) / 2);
                }
            }
            val[v] = a[v] + best;
        }
        g.0 * 1024 + val[0]
    }
}

fn set_partitions(n: usize) -> Vec<Vec<usize>> {
    // restricted growth strings
    let mut out = Vec::new();
    let mut a = vec![0usize; n];
    fn rec(i: usize, mx: usize, a: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if i == a.len() {
            out.push(a.clone());
            return;
        }
        for v in 0..=mx + 1 {
            a[i] = v;
            rec(i + 1, mx.max(v), a, out);
        }
    }
    if n == 0 {
        return out;
    }
    a[0] = 0;
    rec(1, 0, &mut a, &mut out);
    out
}

#[derive(Default, Debug)]
struct Stats {
    configs: u64,
    monos: u64,
    neg: u64,
    zero: u64,
}

fn check_shape(finest: bool, par: &[u8], dtabs: &mut HashMap<Vec<u8>, DTab>, delta: &Vec<i128>, st: &mut Stats) {
    let k = par.len();
    let ch = children_of(par, None);
    let roots: Vec<usize> = (0..k).filter(|&e| par[e] == 0).collect();
    let mut anc = vec![0usize; k];
    for e in 0..k {
        anc[e] = if par[e] == 0 { e } else { anc[par[e] as usize - 1] };
    }
    for part in set_partitions(roots.len()) {
        if finest && part != (0..roots.len()).collect::<Vec<usize>>() {
            continue;
        }
        if part.iter().max().map_or(0, |&m| m + 1) < 2 {
            continue;
        }
        st.configs += 1;
        let mut cls = vec![0usize; k];
        for (i, &e) in roots.iter().enumerate() {
            cls[e] = part[i];
        }
        let br: Vec<usize> = (0..k).map(|e| cls[anc[e]]).collect();
        let pairs: Vec<(usize, usize)> = (0..k)
            .flat_map(|e| (e + 1..k).map(move |f| (e, f)))
            .filter(|&(e, f)| br[e] != br[f])
            .collect();
        let mut cfg = Cfg {
            k,
            par,
            ch: ch.clone(),
            dtabs,
            delta,
            ccache: HashMap::new(),
            xcache: HashMap::new(),
        };
        let mut ycache: HashMap<Vec<((usize, usize), u8)>, (i128, Vec<i128>)> = HashMap::new();
        let full: u32 = (1u32 << k) - 1;
        // enumerate multisets of 5 pair indices, nondecreasing, with full support
        let np = pairs.len();
        let mut idx = [0usize; 5];
        fn rec(
            pos: usize, start: usize, cover: u32, idx: &mut [usize; 5], np: usize, k: usize,
            pairs: &Vec<(usize, usize)>, full: u32, f: &mut dyn FnMut(&[usize; 5]),
        ) {
            let uncovered = k as u32 - cover.count_ones();
            if uncovered > 2 * (5 - pos) as u32 {
                return;
            }
            if pos == 5 {
                if cover == full {
                    f(idx);
                }
                return;
            }
            for i in start..np {
                idx[pos] = i;
                let (e, ff) = pairs[i];
                rec(pos + 1, i, cover | 1 << e | 1 << ff, idx, np, k, pairs, full, f);
            }
        }
        let mut body = |idx: &[usize; 5]| {
            st.monos += 1;
            let mut c: Vec<((usize, usize), u8)> = Vec::new();
            for &i in idx.iter() {
                let p = pairs[i];
                if let Some(last) = c.last_mut() {
                    if last.0 == p {
                        last.1 += 1;
                        continue;
                    }
                }
                c.push((p, 1));
            }
            let g5 = match ycache.get(&c) {
                Some(v) => v.clone(),
                None => {
                    let v = cfg.ycoeff(&c);
                    ycache.insert(c.clone(), v.clone());
                    v
                }
            };
            let mut lb = 2520 * cfg.dp(&g5);
            for j in 0..c.len() {
                let mut b = c.clone();
                b[j].1 -= 1;
                if b[j].1 == 0 {
                    b.remove(j);
                }
                let mut sup = 0u32;
                for &((e, f), _) in &b {
                    sup |= 1 << e | 1 << f;
                }
                let (e, f) = c[j].0;
                let inter = ((sup >> e) & 1) + ((sup >> f) & 1);
                if inter == 0 {
                    continue;
                }
                let w2520 = 2520 * inter as i128 / sup.count_ones() as i128;
                let gb = match ycache.get(&b) {
                    Some(v) => v.clone(),
                    None => {
                        let v = cfg.ycoeff(&b);
                        ycache.insert(b.clone(), v.clone());
                        v
                    }
                };
                let d = cfg.dp(&gb);
                if d < 0 {
                    lb += w2520 * d;
                }
            }
            if lb < 0 {
                st.neg += 1;
                if st.neg <= 20 {
                    println!("LB<0: par={:?} part={:?} c={:?} lb={}", par, part, c, lb);
                }
            } else if lb == 0 {
                st.zero += 1;
            }
        };
        rec(0, 0, 0, &mut idx, np, k, &pairs, full, &mut body);
    }
}

// ------------------------------------------------------------------ bicentroid (proof v2, §7)
// T_S: node 0 = g, edge 0 = central edge g-h (node 1 = h, length 1), then the h-side subtree
// (edges 1..=kh), then the g-side subtree.  Variable edges 1..=k.  Pairs: g-side x h-side.
// Every pair coefficient (degrees 0..5, full support) must be >= 0 for every flow: g and h each
// receive 1/2; a root cluster with exactly one child edge may pass any fraction in [0,1];
// all other clusters the usual relaxed class (each child <= 1/2, total <= 1).
const BS: i128 = 1 << 14;

fn check_bi(kg: usize, kh: usize, sg: &[u8], sh: &[u8], dtabs: &mut HashMap<Vec<u8>, DTab>,
            delta: &Vec<i128>, st: &mut Stats) {
    let k = kg + kh;
    let mut par: Vec<u8> = vec![0];
    for e in 0..kh {
        let p = sh[e] as usize;
        par.push(if p == 0 { 1 } else { (p + 1) as u8 });
    }
    for e in 0..kg {
        let p = sg[e] as usize;
        par.push(if p == 0 { 0 } else { (p + 1 + kh) as u8 });
    }
    let ne = k + 1;
    let ch = children_of(&par, None);
    let hside = |e: usize| e >= 1 && e <= kh;
    let gside = |e: usize| e > kh;
    let pairs: Vec<(usize, usize)> = (1..ne)
        .flat_map(|e| (e + 1..ne).map(move |f| (e, f)))
        .filter(|&(e, f)| (gside(e) && hside(f)) || (hside(e) && gside(f)))
        .collect();
    st.configs += 1;
    let mut xcache: HashMap<Vec<u8>, (i128, Vec<i128>)> = HashMap::new();
    let mut xcoeff = |m: &Vec<u8>, dtabs: &mut HashMap<Vec<u8>, DTab>| -> (i128, Vec<i128>) {
        if let Some(v) = xcache.get(m) {
            return v.clone();
        }
        let mut deg = 0u32;
        let mut den = 1i128;
        for e in 1..ne {
            deg += m[e] as u32;
            den *= fact(m[e] as u32);
        }
        let dl = delta[deg as usize] * fact(deg) / den;
        let mut cl = vec![0usize; ne + 1];
        let mut emap = vec![usize::MAX; ne];
        let mut upar = Vec::new();
        for e in 0..ne {
            let pnode = cl[par[e] as usize];
            if e == 0 || m[e] > 0 {
                emap[e] = upar.len();
                upar.push(pnode as u8);
                cl[e + 1] = upar.len();
            } else {
                cl[e + 1] = pnode;
            }
        }
        let mut um = vec![0u8; upar.len() - 1];
        for e in 1..ne {
            if m[e] > 0 {
                um[emap[e] - 1] = m[e];
            }
        }
        let mut key = upar.clone();
        key.push(255);
        if !dtabs.contains_key(&key) {
            let t = make_dtab_c(&upar, true);
            dtabs.insert(key.clone(), t);
        }
        let tab = &dtabs[&key];
        let vec: Vec<i128> = (0..=ne).map(|p| *tab.d[cl[p]].get(&um).unwrap_or(&0)).collect();
        let res = (dl, vec);
        xcache.insert(m.clone(), res.clone());
        res
    };
    let dp = |g: &(i128, Vec<i128>)| -> i128 {
        let a: Vec<i128> = g.1.iter().map(|v| -v * BS).collect();
        let mut val = vec![0i128; ne + 1];
        for v in (0..=ne).rev() {
            let kids: Vec<usize> = ch[v].iter().cloned().filter(|&w| !(v == 0 && w == 1)).collect();
            let cs: Vec<i128> = kids.iter().map(|&w| val[w] - a[v]).collect();
            let mut best = 0i128;
            if (v == 0 || v == 1) && cs.len() == 1 {
                best = best.min(cs[0]);
            } else {
                for i in 0..cs.len() {
                    assert!(cs[i] % 2 == 0);
                    best = best.min(cs[i] / 2);
                    for j in i + 1..cs.len() {
                        best = best.min((cs[i] + cs[j]) / 2);
                    }
                }
            }
            val[v] = a[v] + best;
        }
        assert!((val[0] + val[1]) % 2 == 0);
        g.0 * BS + (val[0] + val[1]) / 2
    };
    let full: u32 = ((1u32 << k) - 1) << 1;
    let np = pairs.len();
    for d in 0..=5usize {
        if k > 2 * d {
            continue;
        }
        let mut stack: Vec<(usize, usize, u32, Vec<usize>)> = vec![(0, 0, 0, Vec::new())];
        while let Some((pos, start, cover, idx)) = stack.pop() {
            let uncovered = k as u32 - cover.count_ones();
            if uncovered > 2 * (d - pos) as u32 {
                continue;
            }
            if pos == d {
                if cover != full {
                    continue;
                }
                st.monos += 1;
                let mut c: Vec<((usize, usize), u8)> = Vec::new();
                for &i in &idx {
                    let p = pairs[i];
                    if let Some(last) = c.last_mut() {
                        if last.0 == p {
                            last.1 += 1;
                            continue;
                        }
                    }
                    c.push((p, 1));
                }
                let mut cst = 0i128;
                let mut vec = vec![0i128; ne + 1];
                let nsplit: usize = c.iter().map(|&(_, m)| m as usize + 1).product();
                for code in 0..nsplit {
                    let mut x = code;
                    let mut mexp = vec![0u8; ne];
                    let mut den = 1i128;
                    for &((e, f), mu) in &c {
                        let s = (x % (mu as usize + 1)) as u8;
                        x /= mu as usize + 1;
                        mexp[e] += s;
                        mexp[f] += mu - s;
                        den *= fact(s as u32) * fact((mu - s) as u32);
                    }
                    let num: i128 = mexp.iter().map(|&v| fact(v as u32)).product();
                    let w = num / den;
                    let (c0, v) = xcoeff(&mexp, dtabs);
                    cst += w * c0;
                    for p in 0..=ne {
                        vec[p] += w * v[p];
                    }
                }
                let lb = dp(&(cst, vec));
                if lb < 0 {
                    st.neg += 1;
                    if st.neg <= 20 {
                        println!("BI LB<0: sg={:?} sh={:?} c={:?} lb={}", sg, sh, c, lb);
                    }
                } else if lb == 0 {
                    st.zero += 1;
                }
                continue;
            }
            for i in (start..np).rev() {
                let (e, f) = pairs[i];
                let mut idx2 = idx.clone();
                idx2.push(i);
                stack.push((pos + 1, i, cover | 1 << e | 1 << f, idx2));
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let kmin: usize = args[1].parse().unwrap();
    let kmax: usize = args[2].parse().unwrap();
    let ordered = args.iter().any(|a| a == "ordered");
    if args.iter().any(|a| a == "bi") {
        let delta = delta_coeffs_off(std::env::var("OFF").map(|s| s.parse().unwrap()).unwrap_or(2));
        let mut dtabs: HashMap<Vec<u8>, DTab> = HashMap::new();
        for k in kmin..=kmax {
            let t0 = std::time::Instant::now();
            let mut st = Stats::default();
            for kh in 0..=k {
                let kg = k - kh;
                let shs = gen_shapes(kh, ordered);
                let sgs = gen_shapes(kg, ordered);
                for sh in &shs {
                    for sg in &sgs {
                        check_bi(kg, kh, sg, sh, &mut dtabs, &delta, &mut st);
                    }
                }
            }
            println!("bi k={} configs={} monos={} lb_neg={} lb_zero={} time={:.1}s",
                k, st.configs, st.monos, st.neg, st.zero, t0.elapsed().as_secs_f64());
        }
        return;
    }
    let delta = delta_coeffs();
    let mut dtabs: HashMap<Vec<u8>, DTab> = HashMap::new();
    for k in kmin..=kmax {
        let t0 = std::time::Instant::now();
        let shapes = gen_shapes(k, ordered);
        let mut st = Stats::default();
        for s in &shapes {
            check_shape(args.iter().any(|a| a == "finest"), s, &mut dtabs, &delta, &mut st);
        }
        println!(
            "k={} trees={} configs={} monos={} lb_neg={} lb_zero={} time={:.1}s",
            k, shapes.len(), st.configs, st.monos, st.neg, st.zero, t0.elapsed().as_secs_f64()
        );
    }
}
