module

public import Bilayer.Resolution.EvenIR

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


variable {M : ℕ}

/-! # No macroscopic common-layer peak for fixed positive coupling -/

def zeroFee (n : ℕ) (g : ℝ) := (Real.sqrt (g/2))⁻¹ / vol (box n g)

theorem even_pointwise (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    (F : Finset Cell) (k : Rung n) :
    mask n F k * intensity u (evenMode k) ≤
      (if k = 0 then (F.card:ℝ)^2 * (Real.sqrt (g/2))⁻¹ else 0) +
        mask n F k * pole (gamma k) := by
  by_cases hk : k = 0
  · subst k
    simpa using mul_le_mul (mask_le n F 0) (even_zero hn hg hu)
      (intensity_nn _ _) (sq_nonneg _)
  rw [ite_eq_right hk,zero_add]
  exact mul_le_mul_of_nonneg_left (even_bound hn hg.le hu hk) (mask_nonneg _ _ _)

theorem symmetric_upper (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    (hM : 0 < M) (hi : Set.InjOn (wrap n) F) (hA : M^2 ≤ F.card) :
    symmetric F u ≤ zeroFee n g + 5/M := by
  have hF : F.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hA)
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have h := sum_le_sum (s:=univ) fun k _ => even_pointwise hn hg hu F k
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at h
  apply le_of_mul_le_mul_right _ (mul_pos (vol_pos (box n g)) (sq_pos_of_pos hf))
  rw [← mul_assoc,even_identity hg.le hu hF,← mul_assoc,add_mul,zeroFee,
    div_mul_cancel₀ _ (vol_pos _).ne']
  exact (h.trans (add_le_add le_rfl (mask_error hM hi hA g))).trans_eq (by ring)

theorem fee_zero (g : ℝ) : Tendsto (fun n => zeroFee n g) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [vol_rungs,side]
  push_cast
  nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

theorem symmetric_vanishes (hg : 0 < g) {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
    (h : ∀ k, Ground (box (N k) g) (ψ k)) (hN : Tendsto N atTop atTop)
    {D : ℕ → Finset Cell} (hd : Tendsto (fun k => (D k).card) atTop atTop)
    (hi : ∀ᶠ k in atTop, Set.InjOn (wrap (N k)) (D k)) :
    Tendsto (fun k => symmetric (D k) (ψ k)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun k => hb.trans_le (by unfold symmetric; positivity)
  intro b hb
  obtain ⟨M,hM,hε⟩ := small_error (half_pos hb) 0
  rw [add_zero,mul_one] at hε
  filter_upwards [hi,hN.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_ge_atTop (M^2)),((fee_zero g).comp hN).eventually
      (gt_mem_nhds (half_pos hb))] with k hk hn hA ht
  exact (symmetric_upper hn hg (h k) hM hk hA).trans_lt
    ((add_lt_add ht hε).trans_eq (add_halves b))


end Bilayer.Resolution
