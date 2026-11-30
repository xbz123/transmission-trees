/-
  The low and top degrees of the leaf terms (variance proof v2, Corollary 4.2).

  For every rooted tree `T` with at most `6` edges, every node `o` and every monomial `x^m` using
  all edges of `T` with `deg m ≤ 3` or `deg m = 6`, the coefficient of `x^m` in
    `Φ_o = Δ900(n) − V900(T) + V900(T with a pendant edge of length −1 at o)`
  is `0`.  Proof: the coefficient is read from the truncated ring (`read_evB`), the tree is
  renamed to the canonical plane tree with edges `0, …, k − 1` (`V900_mapE`, `pendO_map`), and
  all canonical cases are checked by `native_decide` (`degOK`).
-/
import Transmission.Variance.Skel.Read
import Transmission.Variance.Skel.Degree
import CheckerCore.Gen

namespace Transmission

open WT MvPolynomial Finsupp

set_option linter.unusedSectionVars false

/-! ## Renaming and pendant edges -/

section Rename

variable {E E' E'' : Type*}

mutual
lemma map_map (g : E' → E'') (f : E → E') : ∀ d : WT E, map g (map f d) = map (fun e => g (f e)) d
  | node cs => by simp only [map_node]; rw [mapL_mapL g f cs]
lemma mapL_mapL (g : E' → E'') (f : E → E') :
    ∀ cs : List (E × WT E), mapL g (mapL f cs) = mapL (fun e => g (f e)) cs
  | [] => by simp
  | (e, d) :: cs => by simp only [mapL_cons]; rw [map_map g f d, mapL_mapL g f cs]
end

variable [DecidableEq E] [DecidableEq E'] (f : E → E') (a : E)

mutual
lemma pendT_map : ∀ d : WT E, (∀ x ∈ edges d, f x = f a → x = a) →
    pendT (f a) (map f d) = map (Option.map f) (pendT a d)
  | node cs, h => by
      simp only [map_node, pendT_node]; rw [pendL_mapL cs (by simpa using h)]
lemma pendL_mapL : ∀ cs : List (E × WT E), (∀ x ∈ edgesL cs, f x = f a → x = a) →
    pendL (f a) (mapL f cs) = mapL (Option.map f) (pendL a cs)
  | [], _ => by simp
  | (e, d) :: cs, h => by
      simp only [mapL_cons, pendL_cons]
      have he : f e = f a → e = a := h e (by simp)
      rw [pendL_mapL cs (fun x hx => h x (by simp [hx]))]
      congr 2
      by_cases hea : e = a
      · subst hea
        rw [if_pos rfl, if_pos rfl, map_node, mapL_cons, kids_map, mapL_mapL, mapL_mapL]
        rfl
      · rw [if_neg (fun h' => hea (he h')), if_neg hea,
          pendT_map d (fun x hx => h x (by simp [hx]))]
end

lemma pendO_map (o : Option E) (T : WT E)
    (ho : ∀ a, o = some a → ∀ x ∈ edges T, f x = f a → x = a) :
    pendO (o.map f) (map f T) = map (Option.map f) (pendO o T) := by
  cases o with
  | none =>
    simp only [Option.map_none, pendO, pendA, kids_map, map_node, mapL_cons, mapL_mapL]
    rfl
  | some a =>
    simp only [Option.map_some, pendO, pendA, kids_map, map_node]
    congr 1
    exact pendL_mapL f a T.kids (by rw [← edges_eq_kids]; exact ho a rfl)

end Rename

/-! ## Completeness of the generators -/

lemma mem_pcomps : ∀ v : List ℕ, (∀ x ∈ v, 1 ≤ x) → v ∈ pcomps v.length v.sum
  | [], _ => by simp [pcomps]
  | x :: v, h => by
      have hx := h x List.mem_cons_self
      have ih := mem_pcomps v (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons, pcomps, List.mem_flatMap, List.mem_range,
        List.mem_map]
      refine ⟨x - 1, by omega, v, ?_, by congr 1; omega⟩
      rwa [show x + v.sum - (x - 1 + 1) = v.sum by omega]

lemma forest_nil {cs : List (ℕ × WT ℕ)} (h : edgesL cs = []) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons p cs => obtain ⟨e, d⟩ := p; simp at h

lemma mem_forestsF : ∀ (n f s : ℕ) (cs : List (ℕ × WT ℕ)), n ≤ f →
    edgesL cs = List.range' s n → cs ∈ forestsF f s n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f s cs hf h
    cases n with
    | zero =>
      rw [List.range'_zero] at h
      rw [forest_nil h]; cases f <;> simp [forestsF]
    | succ n =>
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      cases cs with
      | nil => simp at h
      | cons p cs =>
        obtain ⟨e, ⟨ks⟩⟩ := p
        rw [edgesL_cons, List.range'_succ, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        set i := (edges (node ks)).length with hi
        have hin : i ≤ n := by
          have := congrArg List.length h
          simp only [List.length_append, List.length_range'] at this
          omega
        have hsplit : List.range' (e + 1) n =
            List.range' (e + 1) i ++ List.range' (e + 1 + i) (n - i) := by
          have := (List.range'_append (s := e + 1) (m := i) (n := n - i) (step := 1)).symm
          rwa [show i + (n - i) = n by omega, Nat.one_mul] at this
        rw [hsplit] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hi])
        simp only [forestsF, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨i, by omega, ks, ih i (by omega) f (e + 1) ks (by omega) (by simpa using h1),
          cs, ih (n - i) (by omega) f (e + 1 + i) cs (by omega) h2, rfl⟩

lemma mem_trees (k : ℕ) (T : WT ℕ) (h : edges T = List.range k) : T ∈ trees k := by
  obtain ⟨cs⟩ := T
  simp only [trees, List.mem_map]
  exact ⟨cs, mem_forestsF k k 0 cs le_rfl (by simpa [List.range_eq_range'] using h), rfl⟩

lemma map_idxOf {E : Type*} [DecidableEq E] (l : List E) (hl : l.Nodup) :
    l.map (fun e => l.idxOf e) = List.range l.length := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact hl.idxOf_getElem i (by simpa using h1)

/-! ## The finite check -/

/-- The canonical lengths: `x_i = var i`. -/
def gL (v : List ℕ) (i : ℕ) : Bx v := if h : i < v.length then Bx.var v ⟨i, h⟩ else 0

/-- `Φ_o` in the box with bounds `v`. -/
def boxPhi (v : List ℕ) (t : WT ℕ) (o : Option ℕ) : Bx v :=
  D900 (npts (gL v) t) - V900 (gL v) t + V900 (labO (gL v) (-1)) (pendO o t)

/-- All canonical cases. -/
def degOK : Bool :=
  (List.range 7).all fun k => (trees k).all fun t =>
    (none :: (List.range k).map some).all fun o =>
      ([0, 1, 2, 3, 6].filter (k ≤ ·)).all fun d =>
        (pcomps k d).all fun v => Bx.read v (fun i => v.get i) (boxPhi v t o) == 0

theorem degOK_eq : degOK = true := by native_decide

/-! ## The bridge -/

section Bridge

variable {E : Type*} [DecidableEq E]

lemma labO_comp {A : Type*} (g : ℕ → A) (ι : E → ℕ) (v : A) :
    labO (fun e => g (ι e)) v = fun x => labO g v (Option.map ι x) := by
  funext x; cases x <;> rfl

lemma labO_hom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : E → A) :
    (fun x => φ (labO f (-1) x)) = labO (fun e => φ (f e)) (-1) := by
  funext x; cases x <;> simp

/-- The leaf term `Δ900(n) − V900(T) + V900(T with a pendant edge of length −1 at o)`. -/
def phiR {A : Type*} [CommRing A] (f : E → A) (T : WT E) (o : Option E) : A :=
  D900 (npts f T) - V900 f T + V900 (labO f (-1)) (pendO o T)

lemma phiR_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : E → A) (T : WT E)
    (o : Option E) : φ (phiR f T o) = phiR (fun e => φ (f e)) T o := by
  rw [phiR, phiR, map_add, map_sub, D900_map, ← npts_map, ← V900_map, ← V900_map, labO_hom]

/-- **Low and top degrees of a leaf term vanish** (for monomials using all edges). -/
theorem coeff_phiR_small (T : WT E) (hnd : (edges T).Nodup) (o : Option E)
    (ho : ∀ a, o = Option.some a → a ∈ edges T) (m : E →₀ ℕ)
    (hm : ∀ e, e ∈ m.support ↔ e ∈ edges T) (hd : degree m ≤ 3 ∨ degree m = 6) :
    (phiR (X : E → MvPolynomial E ℚ) T o).coeff m = 0 := by
  have hZ : phiR (X : E → MvPolynomial E ℚ) T o =
      MvPolynomial.map (Int.castRingHom ℚ) (phiR (X : E → MvPolynomial E ℤ) T o) := by
    rw [phiR_map]; simp only [map_X]
  rw [hZ, MvPolynomial.coeff_map]
  suffices h : (phiR (X : E → MvPolynomial E ℤ) T o).coeff m = 0 by rw [h]; simp
  set es := edges T with hes
  set l := es.map m with hldef
  have hl : l.length = es.length := List.length_map _
  have hmem : ∀ e ∈ m.support, e ∈ es := fun e he => (hm e).mp he
  have hfun : (fun i => m (entF es l hl i)) = fun i => l.get i := by
    funext i; simp [l, entF]
  have hread := read_evB (l := l) (hl := hl) hnd (phiR X T o) m hmem
    (fun i => le_of_eq (congrFun hfun i))
  rw [← hread, phiR_map, hfun]
  simp only [evB_X]
  set ι : E → ℕ := fun e => es.idxOf e with hι
  have hbox : (fun e => boxV es l hl e) = fun e => gL l (ι e) := by
    funext e
    simp only [boxV, gL, ι]
    by_cases he : e ∈ es
    · rw [dif_pos he, dif_pos (by rw [hl]; exact List.idxOf_lt_length_of_mem he)]; rfl
    · rw [dif_neg he, dif_neg (by rw [hl, List.idxOf_eq_length he]; exact lt_irrefl _)]
  rw [hbox]
  have hinj : ∀ a, o = Option.some a → ∀ x ∈ edges T, ι x = ι a → x = a :=
    fun a _ x hx h => (List.idxOf_inj hx).mp h
  have hrel : phiR (fun e => gL l (ι e)) T o = boxPhi l (map ι T) (o.map ι) := by
    unfold phiR boxPhi npts
    rw [← bsum_mapE (gL l) ι, ← V900_mapE (gL l) ι, labO_comp (gL l) ι (-1),
      ← V900_mapE (labO (gL l) (-1)) (Option.map ι), ← pendO_map ι o T hinj]
  rw [hrel]
  -- the finite check
  have h1 : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ((hm e).mpr he))
  have hsum : l.sum = degree m := by
    rw [hldef, ← List.sum_toFinset _ hnd, Finsupp.degree_apply]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e; simp [hm, es]
  have hk : es.length ≤ degree m := by
    rw [← hl, ← hsum]; exact List.length_le_sum_of_one_le l h1
  have hv : l ∈ pcomps es.length (degree m) := by
    have := mem_pcomps l h1; rwa [hl, hsum] at this
  have hall := degOK_eq
  unfold degOK at hall
  simp only [List.all_eq_true, beq_iff_eq] at hall
  refine hall es.length (List.mem_range.mpr (by omega)) (map ι T)
    (mem_trees _ _ (by rw [edges_map]; exact map_idxOf es hnd)) (o.map ι) ?_ (degree m) ?_ l hv
  · cases o with
    | none => exact List.mem_cons_self
    | some a =>
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨es.idxOf a, ?_, rfl⟩)
      exact List.mem_range.mpr (List.idxOf_lt_length_of_mem (ho a rfl))
  · rw [List.mem_filter, decide_eq_true_iff]
    refine ⟨?_, hk⟩
    rcases hd with hd | hd
    · interval_cases (degree m) <;> simp
    · rw [hd]; simp

end Bridge

end Transmission
