module

public import Bilayer.Weak.Loss

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n : ℕ} {g : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ}

attribute [-instance] XY.configFintype

/-! # Summing over the configurations of the other layer -/

def sectionAt (w : Wave (box n 0)) (b : Bool) (x : Config (plane n)) :=
  if b then sliceR w x else sliceL w x

theorem section_mass (w : Wave (box n 0)) (b : Bool) :
    ∑ x, mass (sectionAt w b x) = mass w := by
  cases b
  · exact (split_mass w).1.symm
  · exact (split_mass w).2.symm

theorem section_swap (w : Wave (box n 0)) (b : Bool) (i j : Site (plane n)) :
    ∑ x, swapCost (sectionAt w b x) i j =
      swapCost w (twoPlanes n (i,b)) (twoPlanes n (j,b)) := by
  symm
  unfold swapCost
  rw [← Equiv.sum_comp (splitConfig n).symm
    (fun σ => (conj (w σ) * w (σ ∘ Equiv.swap (twoPlanes n (i,b)) (twoPlanes n (j,b)))).re),
    Fintype.sum_prod_type]
  change (∑ x, ∑ y, (conj (w (combine x y)) * w
    (combine x y ∘ Equiv.swap (twoPlanes n (i,b)) (twoPlanes n (j,b)))).re) = _
  cases b <;> simp only [combine_swap,ite_true,Bool.false_eq_true,ite_false]
  · exact sum_comm
  · rfl

theorem section_dot (w : Wave (box n 0)) (b : Bool) (i j : Site (plane n)) :
    ∑ x, dotSpin (sectionAt w b x) i j =
      dotSpin w (twoPlanes n (i,b)) (twoPlanes n (j,b)) := by
  by_cases e : i = j
  · subst j
    simp only [dotSpin,ite_true,← mul_sum,section_mass]
  simp only [dotSpin,Equiv.apply_eq_iff_eq,Prod.mk.injEq,e,false_and,ite_false,
    sum_sub_distrib,← sum_div,section_mass,section_swap]

theorem isotropic_dot (hg : 0 ≤ g) (hu : Ground (box n g) u) (i j : Site (box n g)) :
    dotSpin u i j = 3 * C u i j := by
  unfold dotSpin
  split
  next h => rw [h,C_diag hu.1,hu.1]; ring
  next h => rw [(isotropy hg hu h).2,hu.1]; ring

def planeSample (w : Wave (box n 0)) (b : Bool) (r : Rung n) (x y : Cell) :=
  XY.Square.stagger x * XY.Square.stagger y *
    dotSpin w (twoPlanes n (spot n r x,b)) (twoPlanes n (spot n r y,b))

theorem plane_average (w : Wave (box n 0)) (F : Finset Cell) (b : Bool) :
    ∑ z, planar F (sectionAt w b z) =
    (∑ x ∈ F, ∑ y ∈ F, ∑ r, planeSample w b r x y) / (F.card:ℝ)^2 := by
  simp only [planar,← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [sample,← mul_sum,section_dot,planeSample]

theorem layer_eq (w : Wave (box n 0)) (F : Finset Cell) :
    layered F w =
    (∑ x ∈ F, ∑ y ∈ F, ∑ r, (planeSample w false r x y + planeSample w true r x y)) /
      (F.card:ℝ)^2 := by
  simp only [sum_add_distrib,add_div,← plane_average]
  rfl

end Bilayer.Weak
