/-
  Computable truncated polynomials `R[t]/(t^(b+1))` (no Mathlib, so that this module can be
  precompiled to native code for `native_decide`).  The ring axioms are proved in
  `Transmission/Variance/Skel/Trunc.lean`.
-/
universe u v

namespace Transmission

/-- Truncated polynomials `R[t]/(t^(b+1))`. -/
structure Tr (R : Type u) (b : Nat) where
  /-- coefficients of `1, t, …, t^b` -/
  c : Vector R (b + 1)

namespace Tr

variable {R : Type u} {S : Type v} {b : Nat}

/-- Build from the coefficient function. -/
def mk' (f : Fin (b + 1) → R) : Tr R b := ⟨Vector.ofFn f⟩

/-- The coefficient of `t^i` (`0` beyond the truncation). -/
def get [Zero R] (p : Tr R b) (i : Nat) : R := if h : i < b + 1 then p.c[i] else 0

instance [Zero R] : Zero (Tr R b) := ⟨mk' fun _ => 0⟩
instance [Zero R] [One R] : One (Tr R b) := ⟨mk' fun i => if (i : Nat) = 0 then 1 else 0⟩
instance [Zero R] [Add R] : Add (Tr R b) := ⟨fun p q => mk' fun i => p.get i + q.get i⟩
instance [Zero R] [Neg R] : Neg (Tr R b) := ⟨fun p => mk' fun i => -p.get i⟩
instance [Zero R] [Sub R] : Sub (Tr R b) := ⟨fun p q => mk' fun i => p.get i - q.get i⟩
instance [Zero R] [NatCast R] : NatCast (Tr R b) :=
  ⟨fun n => mk' fun i => if (i : Nat) = 0 then (n : R) else 0⟩
instance [Zero R] [IntCast R] : IntCast (Tr R b) :=
  ⟨fun n => mk' fun i => if (i : Nat) = 0 then (n : R) else 0⟩
instance [Zero R] [Add R] [Mul R] : Mul (Tr R b) :=
  ⟨fun p q => mk' fun k => ((List.range (k + 1)).map fun i => p.get i * q.get (k - i)).sum⟩

/-- The constant `r`. -/
def Cc [Zero R] (r : R) : Tr R b := mk' fun i => if (i : Nat) = 0 then r else 0

/-- The variable `t`. -/
def Xc [Zero R] [One R] : Tr R b := mk' fun i => if (i : Nat) = 1 then 1 else 0

/-- Coefficientwise map. -/
def mapc [Zero R] [Zero S] (g : R → S) (p : Tr R b) : Tr S b := mk' fun i => g (p.get i)

end Tr

end Transmission
