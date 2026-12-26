module

public import Bilayer.Pole.Charge
public import Bilayer.Order.Star

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


/-- Coefficients are added when a displacement occurs more than once. -/
def atCell (l : Coefficients) (x : Addr) :=
  (l.map fun z => if x=z.1 then z.2 else 0).sum

theorem rows_on_reach (u : Wave (box n g)) {l : Coefficients}
    (hl : ∀ z ∈ l, z.1 ∈ reachSet k) :
    Lin.val u (rows k l) =
      ∑ x ∈ reachSet k, (atCell l x:ℝ) * Lin.val u (Lin.localLin k x) := by
  induction l with
  | nil => simp [atCell,rows]
  | cons z l ih =>
    have hz := hl z (by simp)
    have hr := ih (fun u hu => hl u (List.mem_cons_of_mem z hu))
    have ha (x : Addr) : atCell (z::l) x = (if x=z.1 then z.2 else 0) + atCell l x := rfl
    change Lin.val u (Lin.mul z.2 (Lin.localLin k z.1) ++ rows k l) = _
    simp only [Lin.val_append,Lin.val_mul,hr,ha,Int.cast_add,Int.cast_ite,
      Int.cast_zero,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',hz,ite_true]

theorem third_round (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {l : Coefficients} (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    {e : Mode n → ℝ} {r : ℤ}
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ)) :
    Lin.val u (Lin.diff (rows 3 l) (Lin.mul r Lin.r300)) ≤
      ∑ x ∈ reachSet 3, projection e x * Lin.val u (Lin.localLin 3 x) := by
  have h₀ : 0 ≤ Lin.val u Lin.r300 := le_trans (abs_nonneg _)
    (third_charge hn hg hu (x:=home) (by simp [home,in_reach]))
  rw [Lin.val_diff,Lin.val_mul,rows_on_reach u hl,sub_le_comm,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr h₀)
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [← sub_mul]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (third_charge hn hg hu hx) (abs_nonneg _)

def firstRows (h v : ℤ) : Lin := Lin.c 27 h ++ Lin.shift (Lin.c 3 v)

theorem first_round (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {d : Mode n → ℝ} {h v : ℤ}
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ)) :
    Lin.val u (firstRows h v) ≤
      -8 * ((𝔼 p, d p * (4+4*zeta p))*obs u 27 + (𝔼 p, d p * (1+parityM p))*g*obs u 3) := by
  have h₁ : obs u 27 ≤ 0 := by
    rw [Signal.obs_plane hn hg hu]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (planeC_nn hg hu)
  have h₂ : g*obs u 3 ≤ 0 := by
    rw [Signal.obs_rung hn hg hu]
    exact mul_nonpos_of_nonneg_of_nonpos hg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (rungC_nn hg hu))
  rw [firstRows,Lin.val_append,Lin.val_c,Lin.val_shift,Lin.val_c]
  linarith only [mul_le_mul_of_nonpos_right hp h₁, mul_le_mul_of_nonpos_right hv h₂]

end Bilayer.Pole
