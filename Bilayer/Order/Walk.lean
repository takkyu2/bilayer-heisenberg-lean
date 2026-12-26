module

public import Bilayer.Order.Modes
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # Exact integration of the dispersion polynomials

The two diagonal signs in a square-lattice walk are independent before
wrapping. For degree m below the side, a return requires both binomial
indices to equal m/2. -/

def grid (n : ℕ) : ℝ := Fintype.card (Rung n)
theorem grid_pos (n : ℕ) : 0 < grid n := by unfold grid; positivity

theorem grid_eq (n : ℕ) : grid n = (side n : ℝ)^2 := by
  simp [grid,Rung,Coord,ZMod.card,sq]

def walkNum (m : ℕ) := if m % 2 = 0 then (m.choose (m/2))^2 else 0
def walkMoment (m : ℕ) : ℝ := (walkNum m : ℝ) / 4^m
def central (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4^m

theorem walk_even (m : ℕ) : walkMoment (2*m) = (central m)^2 := by
  simp [walkMoment,walkNum,central,Nat.centralBinom_eq_two_mul_choose,div_pow,← pow_mul,
    mul_comm 2 m]

theorem walk_odd (m : ℕ) : walkMoment (2*m+1) = 0 := by
  simp [walkMoment,walkNum]

theorem walk_factor (k : Rung n) :
    (4 : ℂ) * gamma k = charC k (-ex n) *
      ((charC k (ex n + ey n) + 1) * (charC k (ex n + -ey n) + 1)) := by
  rw [← mul_assoc,mul_add (charC k (-ex n)) (charC k (ex n + ey n)) 1,mul_one,← charC_add,neg_add_cancel_left,
    add_mul,mul_add,mul_one,mul_add,mul_one,← charC_add,← charC_add,
    neg_add_cancel_left,show ey n + (ex n + -ey n) = ex n by abel]
  rw [charC_neg,charC_neg,charC_ex,charC_ey]
  have h₁ := Complex.add_conj (unitC k.1)
  have h₂ := Complex.add_conj (unitC k.2)
  unfold gamma cosC
  push_cast at *
  linear_combination -h₁ - h₂

theorem charC_nsmul (k x : Rung n) (m : ℕ) : charC k x ^ m = charC k (m • x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,charC_add,pow_succ,ih]

def walkEnd (m i j : ℕ) : Cell := (i + (j:ℤ) - m, (i:ℤ) - j)

theorem walk_wrap (n m i j : ℕ) :
    m • (-ex n) + (i • (ex n + ey n) + j • (ex n + -ey n)) = wrap n (walkEnd m i j) := by
  simp [ex,ey,wrap,walkEnd,Prod.ext_iff,nsmul_eq_mul]
  constructor <;> ring

def pathTerm (k : Rung n) (m i j : ℕ) := charC k (wrap n (walkEnd m i j)) *
  ((m.choose i : ℂ) * m.choose j)

theorem walk_expand (k : Rung n) (m : ℕ) :
    (4 : ℂ)^m * (gamma k : ℂ)^m =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), pathTerm k m i j := by
  rw [← mul_pow,walk_factor,mul_pow,mul_pow,add_pow,add_pow]
  simp only [one_pow,mul_one]
  rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pathTerm,← walk_wrap,charC_add,← charC_nsmul]
  ring

theorem walk_zero {m i j : ℕ} (hm : m < side n) (hi : i ∈ range (m+1))
    (hj : j ∈ range (m+1)) :
    wrap n (walkEnd m i j) = 0 ↔ i = m/2 ∧ j = m/2 ∧ m % 2 = 0 := by
  have h : wrap n (walkEnd m i j) = 0 ↔ walkEnd m i j = 0 := by
    simp only [mem_range] at hi hj
    refine ⟨fun he => box_large 0 hm _ ?_ ?_ he,fun he => he ▸ map_zero _⟩ <;>
      simp [walkEnd,abs_le] <;> omega
  rw [h]
  simp only [walkEnd,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  omega

theorem sum_pathTerm {m i j : ℕ} (hm : m < side n) (hi : i ∈ range (m+1))
    (hj : j ∈ range (m+1)) :
    (∑ k : Rung n, pathTerm k m i j) =
      if i = m/2 then if j = m/2 then (grid n : ℂ) * (walkNum m : ℂ) else 0 else 0 := by
  simp only [pathTerm,← sum_mul,sum_charC,walk_zero hm hi hj,grid,walkNum,Complex.ofReal_natCast]
  split_ifs <;> simp_all only [Nat.cast_zero,mul_zero,zero_mul,sq] <;> grind

theorem sum_walk {m : ℕ} (hm : m < side n) :
    ∑ k : Rung n, gamma k ^ m = grid n * walkMoment m := by
  have h₀ : m/2 ∈ range (m+1) := by simp only [mem_range]; omega
  have hh := sum_congr (s₁:=(univ : Finset (Rung n))) rfl (fun k _ => walk_expand k m)
  rw [← mul_sum,sum_comm (f:=fun k i => ∑ j ∈ range (m+1), pathTerm k m i j)] at hh
  have hs (i : ℕ) (hi : i ∈ range (m+1)) :
      (∑ k : Rung n, ∑ j ∈ range (m+1), pathTerm k m i j) =
      if i = m/2 then (grid n : ℂ) * (walkNum m : ℂ) else 0 := by
    rw [sum_comm,sum_eq_single_of_mem _ h₀]
    · rw [sum_pathTerm hm hi h₀,ite_eq_left rfl]
    intro j hj hne
    rw [sum_pathTerm hm hi hj,ite_eq_right hne,ite_self]
  rw [sum_congr rfl hs,sum_ite_eq',ite_eq_left h₀] at hh
  apply Complex.ofReal_inj.mp
  rw [walkMoment,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_ofNat,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)),
    mul_comm]
  simpa only [Complex.ofReal_pow] using hh

end Bilayer.Order
