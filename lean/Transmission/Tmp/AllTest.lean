import CheckerCore.All
open Transmission Chk

def runA (k : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ok := checkAllK k
  let t1 ← IO.monoMsNow
  IO.println s!"k={k} ok={ok} check={t1-t0}ms"

#eval runA 2
#eval runA 3
#eval runA 4
#eval runA 5
#eval runA 6
#eval runA 7
#eval runA 8
#eval runA 9
#eval runA 10
