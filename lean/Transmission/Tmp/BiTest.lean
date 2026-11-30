import CheckerCore.Bi
open Transmission Chk

def runB (k : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let st := statsBiK k
  let t1 ← IO.monoMsNow
  let ok := checkBiK k
  let t2 ← IO.monoMsNow
  IO.println s!"K={k} monos={st} ok={ok} enum={t1-t0}ms check={t2-t1}ms"

#eval runB 8
#eval runB 9
#eval runB 10
#eval runB 11
