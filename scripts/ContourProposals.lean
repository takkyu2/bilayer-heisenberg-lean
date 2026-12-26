import Bilayer.Loops.Sum
import Bilayer.Seventh.Points

/-! Export two candidate row lists. The kernel proves exact equality with
the original, unabridged plans, including the order of the output rows. -/

open Bilayer.Triplet.Cluster Bilayer.Triplet.Cluster.Diagram
open Compact Weighted Overlap Stamp Slices

namespace ContourInput

def shorten (m : ℕ) (a : Plan) := a.filter (fun t => t.deg ≤ m)
def timesC (m : ℕ) (a b : Plan) : Plan :=
  a.flatMap fun t => (b.filter fun f => t.deg+f.deg ≤ m).map (timesItem t)
def partialPlan (L : Records) (F : ℕ → Rows) (v : List (ℕ × ℕ))
    (m p r : ℕ) (bs : Bool) : Plan :=
  let X := shorten m (fresh 6 (if bs then xs L else ys L))
  let Y := shorten m (fresh 6 (if bs then ys L else xs L))
  let Z := shorten m (fresh 6 (ws L))
  let H := reprice (separate (early m F))
  let C := flipSign X ++ flipSign Y ++ flipSign Z ++ timesC m X Y
  timesC m (inject X) (legPlan r) ++
  timesC m (inject (rotateEnds X)) (legPlan p) ++
  timesC m (inject (rotateEnds Y)) (legPlan r) ++
  flipSign (timesC m (inject ([seedItem] ++ C)) (sent r Y)) ++
  timesC m (inject (H ++ flipSign (reservePlan v) ++ flipSign (timesC m Y H))) (legPlan p)

def encode (e : Row) : ℕ :=
  let ps := e.2.foldr (fun p q => p.1 + 4096*p.2 + 16777216*q) 0
  (16*ps + e.2.length)*18446744073709551616 + 2*e.1.natAbs + (if e.1 < 0 then 1 else 0)

def rows (den : ℕ) (first : Bool) :=
  let p := if first then origin else right
  let q := if first then right else origin
  let T := partialPlan Wide6.stock Wide6.localData Wide6.nearPairs 5 p q first
  gathered (prefixRows ⟨68,100,1,den⟩ T 5)

def output (den : ℕ) (path : System.FilePath) (first : Bool) : IO Unit := do
  let T := rows den first
  let U := T.map encode
  if !eqRows T (U.map fromCode) then throw (IO.userError "unencodable row")
  IO.FS.writeFile path (String.intercalate "\n" (U.map toString) ++ "\n")
  IO.println s!"{path} {U.length} rows"

end ContourInput

def main (args : List String) : IO Unit := do
  let (dir, den) ← match args with
    | [dir] => pure (dir, 242)
    | [dir, "241"] => pure (dir, 241)
    | [dir, "240"] => pure (dir, 240)
    | [dir, "239"] => pure (dir, 239)
    | _ => throw (IO.userError "expected output directory and optional 241, 240 or 239")
  let d : System.FilePath := dir
  IO.FS.createDirAll d
  ContourInput.output den (d / "Forward.txt") true
  ContourInput.output den (d / "Reverse.txt") false
