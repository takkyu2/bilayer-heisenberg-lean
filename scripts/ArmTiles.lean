import Bilayer.Six.Portions

/- Generate a balanced binary partition of the two arm lists. Partitions are
   heuristic. Each leaf has a separate checked equality, and internal nodes use
   Identifies.left or Identifies.right with a second checked integer sum. -/
open Bilayer Bilayer.Dynamic Bilayer.Dynamic.Six Bilayer.Dynamic.Fourth

namespace Candidate

def printRow (name : String) (A : Lin) : IO Unit := do
  IO.println s!"{name} {A.length}"
  for (k, j, c) in A do
    IO.println s!"{k} {j} {c}"

/-- Costs are used to choose cuts and discarded afterwards. -/
def scores (A B : List Arm) : List (List Nat) :=
  A.map fun r => B.map fun s =>
    if remote r s then 1 else 6 + 3 * (localRow r s).length

def pivot (w : List Nat) : Nat := Id.run do
  let total := w.sum
  let mut diff := total
  let mut best := 1
  let mut running := 0
  let mut j := 0
  for x in w do
    j := j+1
    running := running+x
    let d := (running*2-total)+(total-running*2)
    if d < diff then
      best := j
      diff := d
  return best

partial def emit (limit : Nat) (name : String) (A B : List Arm) (C : List (List Nat)) : IO Lin := do
  let w := C.map List.sum
  if w.sum ≤ limit || (A.length ≤ 1 && B.length ≤ 1) then
    let v := together A B
    printRow s!"leaf {name} {w.sum}" v
    return v
  if A.length ≥ 2 then
    let k := pivot w
    let l ← emit limit (name++"L") (A.take k) B (C.take k)
    let r ← emit limit (name++"R") (A.drop k) B (C.drop k)
    let v := merge l r
    printRow s!"left {name} {k}" v
    return v
  let k := pivot C.head!
  let l ← emit limit (name++"L") A (B.take k) (C.map (fun t => t.take k))
  let r ← emit limit (name++"R") A (B.drop k) (C.map (fun t => t.drop k))
  let v := merge l r
  printRow s!"right {name} {k}" v
  return v

def tile (k limit : Nat) : IO Unit := do
  let x := k/10
  let y := k%10
  let a : Addr := ((↑x,↑y),decide (Odd (x+y)))
  let A := leftArms a
  let B := rightArms a
  IO.println s!"begin {x} {y} {A.length} {B.length} {limit}"
  let _ ← emit limit "S" A B (scores A B)
  IO.println "done"

end Candidate

def main (args : List String) : IO Unit := do
  let limit :: ks := args | throw (IO.userError "expected limit then indices")
  for k in ks do
    Candidate.tile k.toNat! limit.toNat!
