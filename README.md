# Transmission problems on trees: Lean formalisations

For a vertex `v` of a tree `T` let `σ(v) = Σ_x d(v, x)` be its transmission. This repository collects
results about the distribution of transmissions in trees, with a shared Lean 4 + Mathlib library.

> **Status: local draft, not published.** The variance theorem is formalised except for one step
> (`exists_good_leaf`, see below).

| Result | Lean | Status |
|---|---|---|
| **Variance theorem.** `V(T) = Σ_{u<v} (σ_u − σ_v)² ≤ V(P_n) = n²(n−2)(n−1)(n+1)(n+2)/180`, equality only for the path. This is Conjecture 2 of Davila (preprint, 28 July 2026), whose `V` is ours divided by `n`; it implies the lower bound in his Conjecture 1. | `lean/Transmission/Variance/` | Proved on paper (independently reviewed). Lean: everything except the core step `exists_good_leaf` |
| TTI: `Σ_{u<v} |σ_u − σ_v| ≤ TTI(P_n)`, equality only for the path | separate repository [`xbz123/tti-tree-conjecture`](https://github.com/xbz123/tti-tree-conjecture) | Complete (0 `sorry`) |

## Layout

```
lean/
  Transmission/Common/     shared: σ, path-like graphs, leaf deletion, distances in pathGraph
  Transmission/Variance/   the variance theorem
```

Each further result gets its own folder next to `Variance/` and reuses `Common/`.

## Variance theorem in Lean

Main statements (`lean/Transmission/Variance/Main.lean`, `variable {n : ℕ}`):

```lean
theorem variance_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 ≤
      (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2)

theorem variance_eq_path_iff (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 =
        (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2) ↔
      Nonempty (T ≃g pathGraph n)
```

with `sigma T v = ∑ x, (T.dist v x : ℤ)` (`Common/Defs.lean`).

| File | Content | Status |
|---|---|---|
| `Variance/Defs.lean` | `V T = n Σσ² − (Σσ)²`, `V_eq_sum_pairs`, `P180` | proved |
| `Variance/Sums.lean` | closed forms of the polynomial range sums | proved |
| `Variance/Path.lean` | value on the path: `180 V = n²(n−2)(n−1)(n+1)(n+2)` | proved |
| `Variance/Spider.lean` | spider `(a, b, 1)`: `180 (V(P_n) − V(T)) = 60ab[(a+b)(a−b)² + a² + b² + 6ab + 4] > 0` | proved |
| `Variance/Core.lean` | `exists_good_leaf`: every non-path tree has a leaf `z` with `V(T) − V(T − z) ≤ V(P_n) − V(P_{n−1})` | **`sorry`** |
| `Variance/Main.lean` | leaf-deletion induction, strictness, statements on `Fin n` | proved from the above |
| `Variance/Axioms.lean` | `#print axioms` | `sorryAx` from `exists_good_leaf` only |

- Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (same as the TTI repository).
- Build: `cd lean && lake exe cache get && lake build`.
