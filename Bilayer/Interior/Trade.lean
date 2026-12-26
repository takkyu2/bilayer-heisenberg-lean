module

public import Bilayer.Interior.Occupy
public import Bilayer.Adjacent.Paid
public import Bilayer.Adjacent.Share
public import Bilayer.Paths.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # Keep the joint amount until the price of the internal trace is known -/

def boundary (z u A B : ℝ) (d : ℕ) :=
  press (room z u A d) (room z u A d) (if 2 ≤ d then -B else B)/(4*z^2)

theorem share {a b p : ℝ} (z : ℝ) :
    press a b p * (1/(2*z^2)) ≤ press a a p / (4*z^2) + press b b p / (4*z^2) := by
  have ht := div_nonneg (show 0 ≤ 61/100*(a-b)^2 by positivity) (show 0 ≤ 4*z^2 by positivity)
  apply sub_nonneg.mp
  exact ht.trans_eq (by unfold press; ring)

theorem trade_closed (hz : 0 < z) {h w y : ℝ} {d : ℕ}
    (hh : 0 ≤ h) (hb : h ≤ B) (ha : 0 ≤ singleCap z u A h d)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (ht : w ≤ Real.sqrt 3 * y) :
    let a := singleCap z u A h d
    press a a h / (4*z^2)*w + ((dropPair z a a h + credit u)/2)*y ≤
      boundary z u A B d * w + Spin.samePrice z u A B d * y := by
  dsimp only
  let e := if 2 ≤ d then h else 0
  let b := if 2 ≤ d then -B else B
  let x := singleCap z u A h d
  let a := room z u A d
  have hi : 0 ≤ e := by unfold e; split <;> first | exact hh | exact le_rfl
  have hsq : 0 ≤ a*a - x*x :=
    sub_nonneg.mpr (mul_self_le_mul_self ha (sub_le_self a hi))
  have haux : 0 ≤ (b+2*e-h)*w + (B-h)*(Real.sqrt 3*y) := by
    unfold b e
    split
    · linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hb) hw,
        mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (Real.sqrt_nonneg 3) hy)]
  apply sub_nonneg.mp
  have hq := q_pos hz
  have hmore := mul_nonneg hsq (show 0 ≤ 61/100*w+Real.sqrt 3*y/3 by positivity)
  refine (div_nonneg (add_nonneg haux hmore) (show 0 ≤ 4*z^2 by positivity)).trans_eq ?_
  change _ = press a a b / (4*z^2)*w + ((dropPair z a a B + credit u)/2)*y -
    (press x x h / (4*z^2)*w + ((dropPair z x x h + credit u)/2)*y)
  have hx : x = a - e := rfl
  rw [hx]
  unfold press dropPair q
  field_simp
  ring

end Bilayer.Triplet.Cluster.Interior
