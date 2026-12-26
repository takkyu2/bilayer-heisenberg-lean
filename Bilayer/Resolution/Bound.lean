module

public import Bilayer.Resolution.Disk

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


variable {M : ℕ}

/-! # A quantitative approximation to the finite-volume peak -/

theorem pointwise (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (F : Finset Cell) (k : Rung n) :
    mask n F k * intensity u (k,false) ≤
      (if k = 0 then (F.card:ℝ)^2 * intensity u (0,false) else 0) +
        (1 + g) * (mask n F k * pole (gamma k)) := by
  by_cases hk : k = 0
  · subst k
    simpa using mul_le_mul_of_nonneg_right (mask_le n F 0) (intensity_nn u (0,false))
  rw [ite_eq_right hk,zero_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (intensity_bound hn hg hu hk) (mask_nonneg _ _ _)

theorem peak_scaled (u : Wave (box n g)) :
    peak u * vol (box n g) = intensity u (0,false) := by
  rw [peak,div_mul_cancel₀ _ (vol_pos _).ne',structureF,
    show flipM (0,false) = ((0,false) : Mode n) from rfl,add_self_div_two]

theorem window_upper (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hM : 0 < M) (hi : Set.InjOn (wrap n) F) (hA : M^2 ≤ F.card) :
    Q F (box n g) u ≤ peak u + 5*(1 + g)/M := by
  have hF : F.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hA)
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have h := sum_le_sum (s:=univ) fun k _ => pointwise hn hg hu F k
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),← mul_sum] at h
  apply le_of_mul_le_mul_right _ (mul_pos (vol_pos (box n g)) (sq_pos_of_pos hf))
  rw [← mul_assoc,window_identity hg hu hF]
  have hh := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mask_error hM hi hA g) (by positivity)))
  rw [← peak_scaled] at hh
  exact hh.trans_eq (by ring)


end Bilayer.Resolution
