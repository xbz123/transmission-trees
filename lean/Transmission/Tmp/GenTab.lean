import Transmission.Variance.Skel.DegCheck
open Transmission WT

def genTab : String := Id.run do
  let mut out := ""
  for j in [1, 2, 3, 4, 5] do
    let ts := trees j
    for ti in List.range ts.length do
      let t := ts.getD ti (node [])
      for oi in List.range (j + 1) do
        let o : Option Nat := if oi = 0 then none else some (oi - 1)
        for d in [4, 5] do
          for v in pcomps j d do
            let val := Bx.read v (fun i => v.get i) (boxPhi v t o)
            if val != 0 then
              out := out ++ s!"{j} {ti} {oi} {v} {val}\n"
  return out

#eval IO.FS.writeFile "C:/Users/16288/AppData/Local/Temp/claude/537f5abf9e0f3007/6e706766-c72a-4660-9991-e2ab7540c89c/scratchpad/xtab.txt" genTab
