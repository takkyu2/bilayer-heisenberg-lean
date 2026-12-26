module

public import Bilayer.Order.Walk

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # Majorization of all even Taylor partial sums in the thermodynamic limit -/

theorem central_pos (m : ℕ) : 0 < central m := by
  unfold central
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos m) (by positivity)

theorem central_le_one (m : ℕ) : central m ≤ 1 := by
  rw [central,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.centralBinom_le_four_pow m

@[simp] theorem central_zero : central 0 = 1 := by simp [central]

theorem central_rec (m : ℕ) :
    2 * ((m:ℝ)+1) * central (m+1) = (2*m+1) * central m := by
  have h : ((m:ℝ)+1) * ↑(m+1).centralBinom = 2 * (2*m+1) * ↑m.centralBinom :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold central
  rw [pow_succ]
  field_simp
  linarith

def term (m : ℕ) := central (2*m) * (central m)^2
def ratio (x : ℝ) := (4*x+1)*(4*x+3)*(2*x+1) / (32*(x+1)^3)

theorem term_step (m : ℕ) : term (m+1) = term m * ratio m := by
  have h (j : ℕ) : central (j+1) = (2*j+1) * central j / (2*((j:ℝ)+1)) := by
    rw [eq_div_iff (by positivity),mul_comm]; exact central_rec j
  unfold term ratio
  rw [show 2*(m+1) = 2*m+1+1 by omega,h,h (2*m),h m]
  push_cast
  field_simp
  ring

@[simp] theorem term_zero : term 0 = 1 := by simp [term]

theorem term_pos (m : ℕ) : 0 < term m :=
  mul_pos (central_pos _) (sq_pos_of_pos (central_pos _))

/-- Rational supersolution, including the first three asymptotic orders. -/
def tailFactor (x : ℝ) := 2*x + 11/12 + (17/96)/(x + 31/136)

theorem tail_step {x : ℝ} (hx : 0 ≤ x) :
    1 + ratio x * tailFactor (x+1) ≤ tailFactor x := by
  unfold ratio tailFactor
  field_simp
  ring_nf
  linarith

def initialSum (m : ℕ) := ∑ j ∈ range m, term j
def ceiling (m : ℕ) := initialSum m + term m * tailFactor m

theorem ceiling_down (m : ℕ) : ceiling (m+1) ≤ ceiling m := by
  rw [ceiling,ceiling,initialSum,initialSum,sum_range_succ,term_step,Nat.cast_add,Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left (tail_step (x:=m) (by positivity)) (term_pos m).le]

theorem ceiling_eight : ceiling 8 ≤ 12857648/10000000 := by
  norm_num [ceiling,initialSum,sum_range_succ,term_step,ratio,tailFactor]

theorem partial_bound (m : ℕ) : initialSum m ≤ 12857648/10000000 := by
  have hm : Monotone initialSum :=
    monotone_nat_of_le_succ (fun i => by
      rw [initialSum,initialSum,sum_range_succ]; exact le_add_of_nonneg_right (term_pos _).le)
  have hc : Antitone ceiling := antitone_nat_of_succ_le ceiling_down
  calc
    initialSum m ≤ initialSum (max 8 m) := hm (le_max_right ..)
    _ ≤ ceiling (max 8 m) := le_add_of_nonneg_right
      (mul_nonneg (term_pos _).le (by unfold tailFactor; positivity))
    _ ≤ ceiling 8 := hc (le_max_left ..)
    _ ≤ _ := ceiling_eight

end Bilayer.Order
