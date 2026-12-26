module

public import Bilayer.Quadratic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-!
# Remote averages detecting the Bragg atom

Use an origin selected by the double sum over a square. A single shift
works for all sites in a fixed finite set, by the Følner estimate. Excise
this set to make the average commute exactly with the probes.
-/

variable {ω : State}

theorem trim_mean (D S : Finset Cell) (hD : D.Nonempty) (hf : (D \ S).Nonempty)
    (f : Cell → ℝ) (hb : ∀ x, |f x| ≤ 1/4) :
    D.expect f ≤ (D \ S).expect f + (S.card : ℝ) / D.card := by
  have h₁ : (∑ i ∈ D ∩ S, f i) ≤ ((D ∩ S).card : ℝ) * (1/4) := by
    simpa using sum_le_sum (s:=D ∩ S) fun i _ => (abs_le.mp (hb i)).2
  have h₂ : -(1/4) ≤ (D \ S).expect f := le_expect hf fun i _ => (abs_le.mp (hb i)).1
  have h₃ : ((D ∩ S).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card inter_subset_right
  have h₄ : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hD
  have h₅ : 0 < ((D \ S).card : ℝ) := by exact_mod_cast card_pos.mpr hf
  have he : (D.card : ℝ) = (D ∩ S).card + ((D \ S).card : ℝ) := by
    exact_mod_cast (card_inter_add_card_sdiff D S).symm
  have ht : ((D \ S).card : ℝ) * (D \ S).expect f = ∑ i ∈ D \ S, f i := by
    rw [expect_eq_sum_div_card,mul_div_cancel₀ _ h₅.ne']
  have hn := Nat.cast_nonneg (α := ℝ) (D ∩ S).card
  conv_lhs => rw [expect_eq_sum_div_card,← sum_inter_add_sum_sdiff D S f]
  rw [div_le_iff₀ h₄,add_mul,div_mul_cancel₀ _ h₄.ne',he]
  nlinarith only [h₁,h₃,ht,mul_le_mul_of_nonneg_left h₂ hn,hn]

theorem anchor {D : Finset Cell} (hD : D.Nonempty) (hω : Bulk g ω) :
    ∃ r ∈ D, bragg ω ≤ D.expect fun x => corr ω x r := by
  have h := bragg_le_moment hω hD
  rw [← mixed_self, mixed_col] at h
  exact exists_le_of_le_expect hD h

theorem shifted_mean (hω : Bulk g ω) (D : Finset Cell) (r x : Cell) :
    (D.expect fun y => corr ω y r) ≤
      ((moved (-r) D).expect fun y => corr ω y x) +
      ((moved (-x) D \ D).card : ℝ) / D.card := by
  have h := boundary_mean D (-x) (fun t => corr ω t r) (fun t => corr_abs hω t r)
  have eq : ((moved (-x) D).expect fun t => corr ω t r) =
      ((moved (-r) D).expect fun t => corr ω t x) := by
    simp only [moved, expect_eq_sum_div_card,sum_map,card_map,Equiv.coe_toEmbedding,
      Equiv.coe_addLeft]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [← corr_shift hω x (-x+t) r, ← corr_shift hω r (-r+t) x]
    simp [add_comm x r]
  rwa [eq] at h

theorem remote (hω : Bulk g ω) (S : Finset Cell) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset Cell, Disjoint F S ∧ K < F.card ∧
      ∀ x ∈ S, bragg ω - ε ≤ F.expect fun y => corr ω y x := by
  have h₁ : ∀ᶠ m in atTop, ∀ x ∈ S,
      ((moved (-x) (square m) \ square m).card : ℝ) / (square m).card ≤ ε/2 :=
    (eventually_all_finset S).mpr fun x _ =>
      (square_folner.2 (-x)).eventually (ge_mem_nhds (by positivity : (0:ℝ)<ε/2))
  have h₂ := (tendsto_const_nhds (x := (S.card : ℝ))).div_atTop square_card_tendsto
  obtain ⟨m,hm,hs,hc⟩ := (h₁.and ((h₂.eventually (ge_mem_nhds
    (by positivity : (0:ℝ) < ε/2))).and
    (square_card_tendsto.eventually (eventually_gt_atTop ((K:ℝ) + S.card))))).exists
  obtain ⟨r,_,hr⟩ := anchor (square_nonempty m) hω
  let D := moved (-r) (square m)
  have hd : D.card = (square m).card := card_map _
  have hbig : K + S.card < D.card := by rw [hd]; exact_mod_cast hc
  have hcard : K < (D \ S).card := by
    have hi : (D ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have he := card_inter_add_card_sdiff D S
    omega
  refine ⟨D \ S,sdiff_disjoint,hcard,fun x hx => ?_⟩
  have ht := trim_mean D S (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (fun t => corr ω t x) (fun t => corr_abs hω t x)
  rw [hd] at ht
  have hh := shifted_mean hω (square m) r x
  dsimp only [D] at *
  linarith only [ht,hh,hs,hr,hm x hx]

end Bilayer.Response
