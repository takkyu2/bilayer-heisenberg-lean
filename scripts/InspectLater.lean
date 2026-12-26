import Bilayer.Seventh.Tables.Wide7Base

/- Discovery only. Keep the products unevaluated until the requested
   indices have been selected. Eagerly evaluating "response" directly
   here also constructs all unselected high-degree tensor products. -/
open Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Slices

structure Pick where
  deg : ℕ
  code : String
  action : Unit → Item

def atom (t : String) (i : ℕ) (a : Item) : Pick :=
  ⟨a.deg,"(slot " ++ t ++ " " ++ toString i ++ ")", fun _ => a⟩

def named (t : String) (l : List Item) := l.zipIdx.map fun p => atom t p.2 p.1

def single (op : Item → Item) (desc : String) (p : Pick) : Pick :=
  ⟨p.deg,"(" ++ desc ++ " " ++ p.code ++ ")", fun _ => op (p.action ())⟩

def double (op : Item → Item → Item) (desc : String) (x y : Pick) : Pick :=
  ⟨x.deg+y.deg,"(" ++ desc ++ " " ++ x.code ++ " " ++ y.code ++ ")",
    fun _ => op (x.action ()) (y.action ())⟩

def crossTerms (f : Item → Item → Item) (desc : String) (X Y : List Pick) :=
  X.flatMap fun x => Y.map (double f desc x)

def paths : List Pick → List Pick
  | [] => []
  | a::l => double (fun a _ => along a) "diagonal" a a ::
    (l.map (double around "around" a) ++ paths l)

def selections : List Pick := Id.run do
  let X := named "lx" (bands 7 (xs Wide7.stock))
  let Y := named "ly" (bands 7 (ys Wide7.stock))
  let Z := named "lz" (bands 7 (ws Wide7.stock))
  let seed := atom "seed" 0 seedItem
  let cut := Z.map (single cutOne "cutOne")
  let tail := (cut ++ crossTerms erase "erase" X Y).filter fun p => 6 < p.deg
  let H := named "initialRows" (separate (early 6 Wide7.localData)) ++ tail
  let neg := single negate "negate"
  let C := (X ++ Y ++ Z).map neg ++ crossTerms timesItem "timesItem" X Y
  let rotate := single rot "rot"
  let front := [neg seed] ++ ((X ++ Y).map fun a => neg (rotate a)) ++ Z.map rotate
  return front ++ crossTerms scatter "scatter" X Y ++ paths X ++ paths Y ++
    (crossTerms timesItem "timesItem" [seed] cut ++ H ++ crossTerms timesItem "timesItem" C H).map neg

def main : IO Unit := do
  let idx := (← IO.FS.readFile "inputs/Later9.txt").splitToList Char.isWhitespace
  let wanted := idx.filterMap String.toNat?
  let l := selections
  IO.println s!"actions {l.length}"
  let mut count8 := 0
  let mut count9 := 0
  for p in l, i in List.range l.length do
    if wanted.contains i then
      let a := p.action ()
      if a.deg == 8 then count8 := count8 + 1 else count9 := count9 + 1
      let k := if a.deg == 8 then count8 else count9
      let T := scale 24 a.rows
      let max := T.foldl (fun m x => Nat.max m x.1.natAbs) 0
      IO.println s!"{i} {a.deg} {k} {T.length} {(keep T).length} {max} {p.code}"
