# Transmission problems on trees: Lean formalisations

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24742200.svg)](https://doi.org/10.5281/zenodo.24742200)

For a vertex `v` of a tree `T` let `σ(v) = Σ_x d(v, x)` be its transmission. This repository collects
results about the distribution of transmissions in trees, with a shared Lean 4 + Mathlib library.

| Result | Lean | Status |
|---|---|---|
| **Variance theorem.** `V(T) = Σ_{u<v} (σ_u − σ_v)² ≤ V(P_n) = n²(n−2)(n−1)(n+1)(n+2)/180`, equality only for the path. This is Conjecture 2 of Davila (preprint, 28 July 2026), whose `V` is ours divided by `n`; it implies the lower bound in his Conjecture 1. | `lean/Transmission/Variance/` | Complete (0 `sorry`) |
| TTI: `Σ_{u<v} \|σ_u − σ_v\| ≤ TTI(P_n)`, equality only for the path | separate repository [`xbz123/tti-tree-conjecture`](https://github.com/xbz123/tti-tree-conjecture) | Complete (0 `sorry`) |

## Main statements

`lean/Transmission/Variance/Main.lean`, with `variable {n : ℕ}`:

```lean
theorem variance_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 ≤
      (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2)

theorem variance_eq_path_iff (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    180 * ∑ u, ∑ v ∈ Ioi u, (sigma T u - sigma T v) ^ 2 =
        (n : ℤ) ^ 2 * (n - 2) * (n - 1) * (n + 1) * (n + 2) ↔
      Nonempty (T ≃g pathGraph n)
```

Here `sigma T v = ∑ x, (T.dist v x : ℤ)` (`Common/Defs.lean`).

## Axioms and trust

`lean/Transmission/Variance/Axioms.lean` prints the axioms. Both theorems depend on
`propext`, `Classical.choice` and `Quot.sound`, and on seven `native_decide` certificates:

| Certificate | File | What is checked |
|---|---|---|
| `degOK_eq` | `Variance/Skel/DegCheck.lean` | low and top degrees of the leaf terms, trees with ≤ 6 edges |
| `tabOK_eq` | `Variance/Skel/CheckTable.lean` | coefficient table `CheckerCore/XTab.lean` (unique centroid) |
| `tabBOK_eq` | `Variance/Skel/BiTable.lean` | coefficient table `CheckerCore/XBTab.lean` (bicentroid) |
| `checkAll_le8`, `checkAll_9`, `checkAll_10` | `Variance/Skel/Run/` | finite check, unique centroid, all plane trees with ≤ 10 edges whose root has at least two branches (the unique-centroid case) |
| `checkBi_all` | `Variance/Skel/Run/Bi.lean` | finite check, bicentroid, all plane trees with ≤ 11 edges, the central edge included |

The finite checks `checkAllK`, `checkBiK` and the coefficient tables live in `CheckerCore/`
(no Mathlib, precompiled with `precompileModules`); `degOK`, `tabOK` and `tabBOK` are defined in
the `Skel/` files listed above. The soundness of the finite checks, i.e. that a `true` result
implies the needed inequality, is proved in Lean (`Skel/CheckA.lean`, `Skel/BiA.lean`).
`native_decide` additionally trusts the Lean compiler and the native implementations of core
`Nat`/`Int`/`Array`/`Thunk` operations. Apart from these seven certificates, the Lean sources of
this project contain no `axiom`, `sorry`, `unsafe`, `implemented_by` or `extern`.

## Layout

```
lean/
  CheckerCore/                 executable finite checks and coefficient tables (precompiled)
  Transmission/Common/         shared: σ, path-like graphs, leaf deletion, distances in pathGraph
  Transmission/Variance/       the variance theorem
    Defs, Sums, Path, Spider   V, closed forms, value on the path, spiders
    Core                       exists_good_leaf: every non-path tree has a good leaf
    Main                       leaf-deletion induction and the final statements
    Skel/                      the criterion (C0) on skeletons, flows, the finite checks
  tools/                       Python/Rust prototypes of the finite checks and their logs
```

Each further result gets its own folder next to `Variance/` and reuses `Common/`.

Comments of the form "variance proof v2, §…" (and `proof_variance_v2.md` in `Common/Line.lean`)
refer to the sections and lemmas of the paper proof, which is not yet published; the Lean
development does not depend on it.

## Build

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (same as the TTI repository).

```
cd lean
lake exe cache get
lake build
```

A build from scratch runs the seven `native_decide` checks, which take more than an hour of CPU
time in total (most of it `checkAll_10`).

To print the axioms of the main theorems after the build (`Axioms.lean` is not part of the
default build target):

```
cd lean
lake env lean Transmission/Variance/Axioms.lean
```

## AI assistance

The Lean formalisation was developed with the assistance of Claude (Anthropic).

## License

Apache License 2.0, see `LICENSE`.
