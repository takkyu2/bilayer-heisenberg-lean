module

public import Bilayer.Weak.Mean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n L : ℕ} {P : Period} {u v : Wave (plane n)} {F : Finset Cell}

/-! # Three physical spin components as a homogeneous quadratic form -/

def dotSpin (u : Wave P) (i j : Site P) :=
  if i = j then 3/4 * mass u else swapCost u i j / 2 - mass u / 4

def sample (u : Wave (plane n)) (r : Rung n) (x y : Cell) :=
  XY.Square.stagger x * XY.Square.stagger y * dotSpin u (spot n r x) (spot n r y)

def planar (F : Finset Cell) (u : Wave (plane n)) :=
  (∑ x ∈ F, ∑ y ∈ F, ∑ r, sample u r x y) / (F.card:ℝ)^2

theorem spot_ne (r : Rung n) {x y : Cell} (h : wrap n x ≠ wrap n y) :
    spot n r x ≠ spot n r y := by
  intro he
  have h' := congrArg (planePos n) he
  simp only [spot,pos_index,add_right_inj] at h'
  exact h h'

theorem sample_eq (h : side n = L+3) (u : Wave (plane n)) (r : Rung n) (x y : Cell)
    (hne : wrap n x ≠ wrap n y) :
    hopping (liftWave h u) (XY.shiftMap L (transport h r) x) (XY.shiftMap L (transport h r) y) +
    XY.Square.stagger x * XY.Square.stagger y *
      diagonal (liftWave h u) (XY.shiftMap L (transport h r) x) (XY.shiftMap L (transport h r) y) =
    sample u r x y := by
  have hv := hopping_convert (sites h) u (spot_ne r hne)
  rw [spot_sign] at hv
  rw [shifted,shifted,liftWave,diagonal_convert,sample,dotSpin,ite_eq_right (spot_ne r hne)]
  linear_combination hv/2

theorem mean_component (h : side n = L+3) (hu : mass u = 1) (x y : Cell)
    (hi : wrap n x = wrap n y → x = y) :
    XY.volume L * component (XY.averaged L (liftWave h u)) x y =
    ∑ r, sample u r x y := by
  by_cases e : x = y
  · subst y
    simp [component,sample,dotSpin,XY.Square.stagger_unit,hu,volume_eq h]
  have he : XY.mass (liftWave h u) = 1 := (mass_eq _ _).trans hu
  rw [component,ite_eq_right e,mul_add,hop_mean,checker_mean he,← sum_add_distrib]
  refine Fintype.sum_equiv (transport h).symm.toEquiv _ _ ?_
  intro i
  obtain ⟨r,rfl⟩ := (transport h).surjective i
  simp only [AddEquiv.toEquiv_eq_coe,EquivLike.coe_coe,AddEquiv.symm_apply_apply]
  exact sample_eq h u r x y (mt hi e)

theorem planar_eq (h : side n = L+3) (hu : mass u = 1) (hi : Set.InjOn (wrap n) F) :
    XY.volume L * score F (XY.averaged L (liftWave h u)) = planar F u := by
  rw [score,← mul_div_assoc,planar,mul_sum]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y hy => mean_component h hu x y (hi hx hy)

end Bilayer.Weak
