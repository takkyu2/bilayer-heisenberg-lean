module

public import Bilayer.Cert.Totals

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Bilayer.Order

variable {n m : ℕ} {g : ℝ}

/-! # Square-lattice walks ending at a diagonal displacement -/

def diagonal (m : ℕ) :=
  if m%2 = 0 ∧ m ≠ 0 then (m.choose (m/2 - 1))*m.choose (m/2) else 0

def tile (k : Rung n) := charC k (ex n + ey n)

theorem target {i j : ℕ} (hm : m+2 < side n) (hi : i ∈ range (m+1)) (hj : j ∈ range (m+1)) :
    wrap n (walkEnd m i j) + (ex n + ey n) = 0 ↔
    i = m/2-1 ∧ j = m/2 ∧ m % 2 = 0 ∧ m ≠ 0 := by
  let x : Cell := walkEnd m i j + ((1,0) + ((0,1) : Cell))
  have he : wrap n x = wrap n (walkEnd m i j) + (ex n + ey n) := by
    simp only [x,map_add,ex,ey]
  have h : wrap n x = 0 ↔ x = 0 := by
    simp only [mem_range] at hi hj
    refine ⟨fun eq => box_large 0 hm _ ?_ ?_ eq,fun eq => eq ▸ map_zero _⟩ <;>
      simp [x,walkEnd,abs_le] <;> omega
  rw [← he,h]
  simp [x,walkEnd,Prod.ext_iff]
  omega

theorem tile_sum {i j : ℕ} (hm : m+2 < side n) (hi : i ∈ range (m+1)) (hj : j ∈ range (m+1)) :
    (∑ k : Rung n, pathTerm k m i j * tile k) =
      if i = m/2 - 1 then if j = m/2 then (grid n : ℂ) * (diagonal m : ℂ) else 0 else 0 := by
  simp only [pathTerm,tile,mul_right_comm (charC _ _) ((_ : ℂ) * _),← charC_add,← sum_mul,
    sum_charC,target hm hi hj,diagonal,grid,Complex.ofReal_natCast]
  split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_mul,mul_zero,zero_mul] <;> grind


theorem diagonal_sum (hm : m+2 < side n) :
    (∑ k : Rung n, (gamma k : ℂ)^m * tile k) = (grid n:ℂ) * diagonal m / 4^m := by
  have h₀ : m/2 ∈ range (m+1) := by simp only [mem_range]; omega
  have h₁ : m/2-1 ∈ range (m+1) := by simp only [mem_range]; omega
  have hh := sum_congr (s₁:=(univ : Finset (Rung n))) rfl
    (fun k _ => congrArg (· * tile k) (walk_expand k m))
  simp only [mul_assoc,sum_mul] at hh
  rw [← mul_sum,sum_comm (f:=fun k i => ∑ j ∈ range (m+1), pathTerm k m i j * tile k)] at hh
  have hs (i : ℕ) (hi : i ∈ range (m+1)) :
      (∑ k : Rung n, ∑ j ∈ range (m+1), pathTerm k m i j * tile k) =
      if i = m/2 - 1 then (grid n : ℂ) * (diagonal m : ℂ) else 0 := by
    rw [sum_comm,sum_eq_single_of_mem _ h₀]
    · rw [tile_sum hm hi h₀,ite_eq_left rfl]
    intro j hj hne
    rw [tile_sum hm hi hj,ite_eq_right hne,ite_self]
  rw [sum_congr rfl hs,sum_ite_eq',ite_eq_left h₁] at hh
  rw [eq_div_iff (pow_ne_zero _ (by norm_num : (4:ℂ) ≠ 0)), mul_comm]
  exact hh

theorem sum_cos_cos (hm : m+2 < side n) :
    (∑ k : Rung n, gamma k ^ m * (cosC k.1 * cosC k.2)) =
      grid n * (diagonal m:ℝ) / 4^m := by
  let F := fun k : Rung n => (gamma k:ℂ)^m * tile k
  let r : Rung n ≃ Rung n := Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)
  have he (k : Rung n) :
      2 * (gamma k ^ m * (cosC k.1 * cosC k.2)) = (F k).re + (F (r k)).re := by
    have hr : gamma (r k) = gamma k := by simp [gamma,r]
    simp only [F,tile,charC_add,charC_ex,charC_ey,hr,← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
    simp [r,unitC_neg,cosC]
    ring
  have h := congrArg Complex.re (diagonal_sum hm)
  change (∑ k, F k).re = _ at h
  rw [← Complex.ofReal_natCast (diagonal m),← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat (n:=4),← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re,Complex.re_sum] at h
  have H := sum_congr (s₁:=univ) rfl fun k _ => he k
  rw [← mul_sum,sum_add_distrib,Equiv.sum_comp r (fun k => (F k).re)] at H
  linarith

end Bilayer.Angular
