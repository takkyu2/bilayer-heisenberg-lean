import Bilayer.Six.Upper

/- Untrusted proposal inspection. Use reduction theorems in Bilayer.Six.{Energy,Sparse,Upper}
   for the exact semantics of the normal form, never this command's output. -/

open Bilayer Bilayer.Dynamic Bilayer.Dynamic.Six Bilayer.Dynamic.Fourth

def inspectFifth (sparse upper : Bool) (x y : ℕ) : IO Unit := do
  let a : Addr := ((↑x,↑y),decide (Odd (x+y)))
  let r := treeAt (join (tilt a) a)
  let s := treeAt (tilt a)
  let mut tab : Std.HashMap (ℕ × ℕ) ℤ := {}
  let mut N := 0
  let mut rest := r
  for i in r do
    rest := rest.tail
    let z := if upper && x == 0 && y == 0 then
        sparseEnergy [i] [i] ++ Lin.mul 2 (sparseEnergy [i] rest)
      else if sparse then sparseEnergy [i] s else energyRow [i] s
    N := N+z.length
    for (id,k,t) in z do
      let idx := (id,k)
      tab := tab.insert idx (tab.getD idx 0+t)
  let out := (tab.toList.filter fun w => decide (w.2 ≠ 0)).mergeSort fun a b =>
    decide (a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 ≤ b.1.2)
  IO.println s!"entry {x} {y} {N} {out.length}"
  for ((id,k),t) in out do
    IO.println s!"{id} {k} {t}"

def main (args : List String) : IO Unit := do
  let upper := args.head? == some "--upper"
  let sparse := upper || args.head? == some "--sparse"
  for a in (if sparse then args.drop 1 else args) do
    let xy := a.toNat!
    inspectFifth sparse upper (xy/10) (xy%10)
