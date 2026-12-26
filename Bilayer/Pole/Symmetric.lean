module

public import Bilayer.Pole.Turn

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


theorem reindex_around (H : Addr → ℝ) (hH : ∀ x f, H (orient f x) = H x) :
    (∑ x ∈ reachSet k, H x * around u k x) =
      (∑ x ∈ reachSet k, H x * Dynamic.central u k x) / vol (box n g) := by
  have hv : (Fintype.card (Pose n) : ℝ) = 8 * vol (box n g) := by
    change _ = 8 * (Fintype.card (Mode n) : ℝ)
    simp [Pose,Frame,Fintype.card_prod]
  have he (f : Frame) : (∑ x ∈ reachSet k, H x * Dynamic.central u k (orient f x)) =
      ∑ x ∈ reachSet k, H x * Dynamic.central u k x := by
    simpa only [hH] using reindex_reach (k:=k) f (fun x => H x * Dynamic.central u k x)
  simp only [around_mean,hv,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  rw [show Fintype.card Frame = 8 by decide +kernel]
  push_cast
  field_simp

def oddSymbol (u : Wave (box n g)) (k : ℕ) (p : Mode n) : ℝ :=
  ∑ x ∈ reachSet k, orbit x p * around u k x

/-- The odd moment has a finite cosine series against *any* multiplier
invariant under reversal of the first wave number. -/
theorem orbit_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (w : Mode n → ℝ) (hw : ∀ p, w (mirrorX p) = w p) :
    ∑ p, w p * spectrum u p k = ∑ p, w p * oddSymbol u k p := by
  rw [odd_average hu hk hn]
  change (∑ x ∈ reachSet k, ((∑ p, w p * pairChar x p) / vol (box n g)) *
    Dynamic.central u k x) = _
  simp only [mirrorX_sum w hw,oddSymbol,mul_sum]
  rw [sum_comm (s:=(univ : Finset (Mode n)))]
  simp only [← mul_assoc,← sum_mul]
  rw [reindex_around (fun x => ∑ p, w p * orbit x p) (by intros; simp only [orbit_orient])]
  conv_rhs => rw [sum_div]
  exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

end Bilayer.Pole
