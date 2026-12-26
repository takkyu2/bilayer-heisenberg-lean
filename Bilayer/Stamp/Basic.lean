module

public import Bilayer.Stamp.Plot
public import Bilayer.Stamp.Term

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

def legPlan (p : ℕ) := [item 0 [(1,[(0,p+1)])]]

def reserveItem (e : ℕ × ℕ) := item e.1 [(3*(e.2:ℤ),[])]
def reservePlan (v : List (ℕ × ℕ)) := v.map reserveItem

theorem leg_valid (hr : Domain s z t) (n p : ℕ) :
    ValidAt s (plot n) z t (legPlan p) := by
  intro a ha
  have hx := net_charge (α:=plot n) hr 0 (1,[(0,p+1)])
  rw [List.mem_singleton.mp ha,dot,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hr.nonneg]
  simpa only [item,amount,amountAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hx

theorem leg_read (n : ℕ) (z t : ℝ) (p : ℕ) :
    readAt (plot n) z t (legPlan p) = leg z (atPt n p) := by
  simp [legPlan,readAt,dot,item,amountAt,net,Compact.decode,weave,leg,atPt]

theorem reserve_valid (hr : Domain s z t) (n : ℕ) (v : List (ℕ × ℕ)) :
    Paid s n z t (reservePlan v) := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  exact item_paid hr _ _ _

theorem reserve_read (n : ℕ) (z t : ℝ) (v : List (ℕ × ℕ)) :
    interpret n z t (reservePlan v) = (2*(credit (rate v t):ℂ)) • (1:BellVec n) := by
  induction v with
  | nil => simp [reservePlan,rate,credit]
  | cons e v ih =>
    rw [reservePlan,List.map_cons,← reservePlan,calc_cons',ih,Item.eval,reserveItem]
    have he (x : ℤ) : value n z [(x,[])] = (x:ℂ) • (1:BellVec n) := by
      rw [value_cons,show value n z [] = 0 from rfl,add_zero]
      rfl
    simp only [item,he,smul_smul,← add_smul,credit,rate,List.map_cons,List.sum_cons]
    push_cast
    congr 1
    ring
end Bilayer.Triplet.Cluster.Stamp
