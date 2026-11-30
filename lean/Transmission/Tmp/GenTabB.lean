import Transmission.Variance.Skel.DegCheck
open Transmission WT

def gLB (v : List Nat) (i : Nat) : Bx v := if i = 0 then 1 else gL v i

def boxPhiB (v : List Nat) (t : WT Nat) (o : Option Nat) : Bx v :=
  D900 (npts (gLB v) t) - V900 (gLB v) t + V900 (labO (gLB v) (-1)) (pendO o t)

def genTabB : String := Id.run do
  let mut out := ""
  for j in [1, 2, 3, 4, 5, 6] do
    let ts := trees j
    for ti in List.range ts.length do
      let t := ts.getD ti (node [])
      for oi in List.range (j + 1) do
        let o : Option Nat := if oi = 0 then none else some (oi - 1)
        for d in [0, 1, 2, 3, 4, 5] do
          for w in pcomps (j - 1) d do
            let v := 0 :: w
            let val := Bx.read v (fun i => v.get i) (boxPhiB v t o)
            if val != 0 then
              out := out ++ s!"{j} {ti} {oi} {v} {val}\n"
  return out

#eval IO.FS.writeFile "C:/Users/16288/AppData/Local/Temp/claude/537f5abf9e0f3007/6e706766-c72a-4660-9991-e2ab7540c89c/scratchpad/xbtab.txt" genTabB
