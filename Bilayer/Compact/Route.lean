module

public import Bilayer.Compact.Exact

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Optional translations and coordinate exchanges for the output

The candidate contains one 13-bit suggestion per surviving monomial.
Missing or arbitrary suggestions are permitted. No suggestion can remove
a term, and changing the representative preserves the sum of placements.
-/

def keep (T : Rows) := T.filter fun e => !e.2.isEmpty && distinct (sites e.2)
def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,x => x%8192 :: digits k (x/8192)

def route (c : Chart) : Rows → List ℕ → Rows
  | [],_ => []
  | e::T,h => (e.1,setOrigin c (h.headD 0) e.2) :: route c T h.tail

def shifted (c : Chart) (h : List ℕ) (T : Rows) :=
  group (route c (keep T) (h.flatMap (digits 128)))

theorem keep_eq (n : ℕ) (z : ℝ) (T : Rows) :
    stripVac (copies n (value n z (keep T))) = stripVac (copies n (value n z T)) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [keep,List.filter_cons,← keep,value_cons,map_add,map_add]
    split
    · rw [value_cons,map_add,map_add,ih]
    next h =>
      rw [ih]
      apply (add_eq_right.mpr ?_).symm
      by_cases he : e.2 = []
      · simp only [localVal,he,decode,List.map_nil,localNet,weave_nil,map_smul,copies_eq (1 : BellVec n)]
        simp only [pull_one,map_sum,stripVac_one,sum_const_zero,smul_zero]
      have hn : ¬distinct (sites e.2) := by simpa [he] using h
      rw [localVal,localNet,weave_zero z _ (mt (distinct_net _).mpr hn),smul_zero,map_zero,map_zero]

theorem route_eq (hc : c.Fits n) (hs : limited c) (hz : 0 < z) (T : Rows) (h : List ℕ) :
    copies n (value n z (route c T h)) = copies n (value n z T) := by
  induction T generalizing h with
  | nil => rfl
  | cons e T ih =>
    rw [route,value_cons,value_cons,map_add,map_add,map_smul,map_smul,ih]
    exact congrArg (fun v => (e.1:ℂ) • v + copies n (value n z T)) (setOrigin_eq hc hs hz _ _)

theorem shifted_eq (hc : c.Fits n) (hs : limited c) (hz : 0 < z) (T : Rows) (h : List ℕ) :
    stripVac (copies n (value n z (shifted c h T))) = stripVac (copies n (value n z T)) := by
  rw [shifted,value_group,route_eq hc hs hz,keep_eq]

end Bilayer.Triplet.Cluster.Diagram.Compact
