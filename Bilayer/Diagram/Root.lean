module

public import Bilayer.Diagram.Frame

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Marking one endpoint in an orbit

The derivative counts the endpoints with multiplicity. This also works
for small boxes because every product with a collision vanishes. -/

variable {n : ℕ} {z : ℝ} {r : Rung n}

def localNet (n : ℕ) (z : ℝ) (w : Net) := weave z (wrap n) w
def summed (n : ℕ) (z : ℝ) (w : Net) := copies n (localNet n z w)
def face (w : Net) (b : Bool) := if b then relabel Prod.swap w else w
def rooted (j : Cell) (w : Net) : List Net :=
  (ends w).map (fun a => relabel (fun k => j-a+k) w)

theorem mulL {α β : Type} [Semiring β] (x : β) (L : List α) (F : α → β) :
    x * (L.map F).sum = (L.map fun a => x * F a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [mul_add,ih]

theorem hit_weave (z : ℝ) (f : Cell → Rung n) (r : Rung n) (w : Net) :
    hit r (weave z f w) =
      ((ends w).map fun a => if r = f a then weave z f w else 0).sum := by
  have h (i j : Rung n) : hit r (cord z i j) =
      (if r = i then cord z i j else 0) + (if r = j then cord z i j else 0) := by
    by_cases he : i = j
    · simp [he]
    by_cases e : r = i
    · subst r; rw [cord_left,ite_eq_left rfl,ite_eq_right he,add_zero]
    by_cases e' : r = j
    · subst r; rw [cord_right,ite_eq_right e,ite_eq_left rfl,zero_add]
    rw [cord_clear e e',ite_eq_right e,ite_eq_right e',zero_add]
  induction w with
  | nil => simp [ends,hit_one]
  | cons p w ih =>
    rw [weave_cons,hit_mul,ih,h,show ends (p::w) = p.1::p.2::ends w from rfl]
    simp only [List.map_cons,List.sum_cons,add_mul,ite_mul,zero_mul,mulL,
     mul_ite,mul_zero,add_assoc]

theorem translate_hit (z : ℝ) (r : Cell) (w : Net) (n : ℕ) :
    (∑ i : Rung n, hit (wrap n r) (weave z (fun a => i+wrap n a) w)) =
      ((rooted r w).map (localNet n z)).sum := by
  simp only [hit_weave,rooted,List.map_map,comp_def,localNet,weave_relabel]
  generalize ends w = t
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]
    congr 1
    rw [sum_eq_single (wrap n r - wrap n a)]
    · rw [ite_eq_left (sub_add_cancel _ _).symm]
      simp only [map_add,map_sub]
    · intro b _ h
      rw [ite_eq_right (fun e => h (eq_sub_of_add_eq e.symm))]
    simp

theorem hit_summed (hz : 0 < z) (n : ℕ) (r : Cell) (w : Net) :
    hit (wrap n r) (summed n z w) =
      ∑ b : Bool, ((rooted r (face w b)).map (localNet n z)).sum := by
  rw [summed,copies_eq,sum_comm,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← translate_hit,map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [localNet,pull_weave hz]
  cases b
  · rfl
  rw [face,ite_eq_left rfl,weave_relabel]
  rfl

theorem summed_shift (hz : 0 < z) (n : ℕ) (r : Cell) (w : Net) :
    summed n z (relabel (fun a => r+a) w) = summed n z w := by
  unfold summed localNet
  conv_rhs => rw [← copies_shift _ (wrap n r),pull_weave hz]
  rw [weave_relabel]
  simp only [comp_def,map_add,Equiv.coe_addLeft]

theorem summed_swap (hz : 0 < z) (n : ℕ) (w : Net) :
    summed n z (relabel Prod.swap w) = summed n z w := by
  unfold summed localNet
  conv_rhs => rw [← copies_swap,pull_weave hz]
  rw [weave_relabel]
  rfl

theorem summed_number (n : ℕ) (z : ℝ) (w : Net) :
    number (summed n z w) = (2*w.length:ℂ) • summed n z w := by
  rw [summed,localNet,copies_number,number_weave,map_smul]

theorem summed_iso (hz : 0 < z) (n : ℕ) (w : Net) : Isotropic (summed n z w) := by
  simp only [summed,copies_eq,localNet,pull_weave hz]
  constructor
  · simp only [map_sum,(weave_iso hz _ w).1]
  intro b
  simp only [map_sum,(weave_iso hz _ w).2 b]

end Bilayer.Triplet.Cluster.Diagram
