module

public import Bilayer.Diagram.Weave

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A sum over all placements of the horizontal edge -/

variable {n : ℕ} {z : ℝ} {i j : Rung n} {x y : BellVec n}

def place (i : Rung n) (b : Bool) : Equiv.Perm (Rung n) :=
  (if b then flipAxis n else Equiv.refl _).trans (Equiv.addLeft i)

def copies (n : ℕ) : Op (Rung n) := ∑ i, ∑ b : Bool, pull (place i b)

def Invariant (x : BellVec n) : Prop := ∀ i b, pull (place i b) x = x

theorem place_zero (i : Rung n) (b : Bool) : place i b 0 = i := by
  cases b <;> simp [place,flipAxis]

theorem place_ex (i : Rung n) (b : Bool) : place i b (ex n) = i+lattice n b := by
  cases b <;> rfl

theorem copies_eq (x : BellVec n) :
    copies n x = ∑ i, ∑ b : Bool, pull (place i b) x := by
  simp only [copies,LinearMap.sum_apply]

theorem pull_comp {R : Type} [Fintype R] [DecidableEq R]
    (e e' : Equiv.Perm R) (x : Poly R) : pull e (pull e' x) = pull (e'.trans e) x := rfl

theorem copies_trans (x : BellVec n) (i : Rung n) :
    pull (Equiv.addLeft i) (copies n x) = copies n x := by
  simp only [copies_eq,map_sum,pull_comp]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j =>
    sum_congr rfl fun b _ => ?_
  apply congrArg (fun e => pull e x)
  ext a <;> simp [place]

theorem copies_flip (x : BellVec n) :
    pull (flipAxis n) (copies n x) = copies n x := by
  simp only [copies_eq,map_sum,pull_comp]
  refine Fintype.sum_equiv (flipAxis n) _ _ fun j =>
    Fintype.sum_equiv ((Equiv.swap false true)) _ _ fun b => ?_
  cases b <;> rfl

theorem invariant_copies (x : BellVec n) : Invariant (copies n x) := by
  intro i b
  cases b
  · exact copies_trans x i
  change pull ((flipAxis n).trans (Equiv.addLeft i)) _ = _
  rw [← pull_comp,copies_flip,copies_trans]

theorem copies_shift (x : BellVec n) (i : Rung n) :
    copies n (pull (Equiv.addLeft i) x) = copies n x := by
  simp only [copies_eq,pull_comp]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (j:Rung n) b => pull (place j b) x)]
  refine sum_congr rfl fun b _ => Fintype.sum_equiv (Equiv.addRight
    (if b then flipAxis n i else i)) _ _ fun j => ?_
  apply congrArg (fun e => pull e x)
  ext a <;> cases b <;> simp [place,flipAxis]

theorem copies_swap (x : BellVec n) :
    copies n (pull (flipAxis n) x) = copies n x := by
  simp only [copies_eq,pull_comp]
  refine sum_congr rfl fun j _ => Fintype.sum_equiv (Equiv.swap false true) _ _ fun b => ?_
  cases b <;> rfl

theorem copies_number (x : BellVec n) :
    number (copies n x) = copies n (number x) := by simp only [copies_eq,map_sum,pull_number]

theorem total_copies (x : BellVec n) :
    total (copies n x) ≤ (Fintype.card (Rung n) : ℝ) * (2*total x) := by
  rw [copies_eq]
  refine (total_sum _ _).trans (le_trans (sum_le_sum fun i _ => total_sum _ _) ?_)
  simp [total_pull]

theorem pull_pairOp (e : Equiv.Perm (Rung n)) (z : ℝ) (i j : Rung n) (x : BellVec n) :
    pull e (pairOp z i j x) = pairOp z (e i) (e j) (pull e x) := by
  rw [pairOp,pairOp,adjusted_eq,adjusted_eq,pull_tilt,pull_edge,pull_tilt]

theorem pull_jet (e : Equiv.Perm (Rung n)) (i j : Rung n) (x : BellVec n) :
    pull e (jet i j x) = jet (e i) (e j) (pull e x) := by
  simp only [jet,pull_mul,map_add,pull_one,away_eq,map_sub,pull_hit]

theorem vacuum_eq (z : ℝ) (hx : Invariant x) :
    vacuumColumn z x = copies n (dressed (pairOp z 0 (ex n)) (jet 0 (ex n) x) 1) := by
  simp only [vacuumColumn,copies_eq,dressed_one,reciprocal_jet,pull_mul,pull_jet,
    pull_pairOp,place_zero,place_ex,map_neg,hx _ _]

end Bilayer.Triplet.Cluster.Diagram
