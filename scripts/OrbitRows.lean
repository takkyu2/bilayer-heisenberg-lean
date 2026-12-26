import Bilayer.Six.Pool

/- Produce integer candidates. The semantic and size theorems about the
   operator expansion are separate from this program. -/
open Bilayer Bilayer.Dynamic Bilayer.Dynamic.Six Bilayer.Dynamic.Fourth

def sample (x y : ℕ) : IO Unit := do
  let a : Addr := ((↑x,↑y),decide (Odd (x+y)))
  let A := leftArms a
  let B := rightArms a
  let l := summarized A B
  let count := (A.map fun r => (sparseEnergy [r] B).length).sum
  IO.println s!"arms {x} {y} {A.length} {B.length}"
  IO.println s!"entry {x} {y} {count} {l.length}"
  for (k,j,c) in l do
    IO.println s!"{k} {j} {c}"

def main (args : List String) : IO Unit := do
  for a in args do
    let xy := a.toNat!
    sample (xy/10) (xy%10)
