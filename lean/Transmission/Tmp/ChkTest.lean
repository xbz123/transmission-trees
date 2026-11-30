import CheckerCore.Check
open Transmission Chk

def runK (k : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let st := statsK k
  let t1 ← IO.monoMsNow
  let ok := checkK k
  let t2 ← IO.monoMsNow
  IO.println s!"k={k} trees={st.1} monos={st.2} ok={ok} enum={t1-t0}ms check={t2-t1}ms"

#eval runK 6
#eval runK 7



