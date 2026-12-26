module

public import Bilayer.Pole.Angles

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {ι : Type} [Fintype ι] {g : ℝ} {u : Wave (box n g)} {k : ℕ}
set_option maxHeartbeats 500000

def branch (s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :=
  if p.2 = s then quadratic r f (parityM p * cosC p.1.1) (parityM p * cosC p.1.2)
  else 0

theorem branch_x (s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    reflectWeight false (pattern n false s r f) p = branch s r f p := by
  rw [reflection_square,square_expansion,rotor_re,rotor_re]
  rfl

theorem branch_y (s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    reflectWeight true (pattern n true s r f) (flipM p) = branch s r f p := by
  rw [reflection_square,square_expansion,rotor_re,rotor_re]
  rfl

def bothDirections (a : Mode n → ℝ) (p : Mode n) := (a p + a (flipM p))/2

theorem branch_pair (s : Bool) (r : ι → CellIndex) (f : ι → ℝ)
    {a : Mode n → ℝ} {c : ℝ}
    (h : ∀ d, 0 ≤ c * ∑ p, reflectWeight d (pattern n d s r f) p * a p) :
    0 ≤ c * ∑ p, branch s r f p * bothDirections a p := by
  have h₀ := h false
  have h₁ := h true
  rw [← Equiv.sum_comp flip_inv.toPerm (fun p =>
    reflectWeight true (pattern n true s r f) p * a p)] at h₁
  simp only [Function.Involutive.coe_toPerm,branch_y] at h₁
  simp only [branch_x] at h₀
  simp only [bothDirections,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  linarith only [h₀,h₁]

theorem gram_even (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (s : Bool) {r : ι → CellIndex} (f : ι → ℝ)
    (h : ∀ i, k ≤ (r i).1 ∧ (r i).1+k ≤ n) :
    0 ≤ (-1:ℝ)^k * ∑ p, branch s r f p * spectrum u p (k+k) := by
  exact branch_pair s r f (a := fun p => densityAt u p (k+k))
    fun d => signed_even hg hu (pattern_strip d s r f h)

def resolvent (u : Wave (box n g)) (p : Mode n) (t : ℝ) :=
  bothDirections (fun k => densityPole u k t) p

theorem gram_pole (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (s : Bool) {r : ι → CellIndex} (f : ι → ℝ)
    (h : ∀ i, (r i).1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∑ p, branch s r f p * resolvent u p t := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1)
  rw [mul_zero]
  exact branch_pair s r f (a := fun p => densityPole u p t) fun d => by
    rw [one_mul]
    exact signed_pole hg hu
      (pattern_strip (k := 0) d s r f fun i => ⟨Nat.zero_le _,h i⟩) ht

end Bilayer.Pole
