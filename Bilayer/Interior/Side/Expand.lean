module

public import Bilayer.Exchange.Reward

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Adjacent Spin Corner Paths

variable {R : ℝ} {f : ℕ → ℝ}

theorem rate_less {L : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hb : 0 ≤ b) (hA : b ≤ A) (hB : 0 ≤ B) (hr : b ≤ r) (hl : r ≤ L)
    (d : ℕ) (hd : d ≤ 3) :
    rate z u (A+(r-b)) (B+b) d - shift z u (A+(r-b)) b d ≤
      rate z u (A+(L-b)) (B+b) d - shift z u (A+(L-b)) b d := by
  let e := if d = 0 then 0 else b
  have he : e ≤ b := by unfold e; split <;> first | assumption | rfl
  have h (c : ℝ) :
      rate z u c (B+b) d - shift z u c b d =
        price z u (room z u c (d+1)-e) (singleMax z u c) (B+b) := by
    unfold rate shift e value price
    split <;> ring
  rw [h,h]
  have hq := q_pos hz
  have hf := (Spin.factor_le hu hu').1
  have hs := stake_nonneg hz hu
  have ht : 0 ≤ 4-((d+1:ℕ):ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : d+1 ≤ 4))
  have ha : 0 ≤ room z u (A+(r-b)) (d+1) - e := by
    unfold room
    linarith only [mul_nonneg ht hs,hr,he,hA]
  have h₀ := sub_nonneg.mpr hr
  have h₁ := hb.trans hA
  have hx : 0 ≤ singleMax z u (A+(r-b)) := by unfold singleMax; positivity
  have h₂ : room z u (A+(r-b)) (d+1)-e ≤ room z u (A+(L-b)) (d+1)-e := by
    unfold room; linarith
  have h₃ : singleMax z u (A+(r-b)) ≤ singleMax z u (A+(L-b)) := by
    unfold singleMax; linarith
  have hh₀ := ha.trans h₂
  have hh₁ := hx.trans h₃
  unfold price ratio
  gcongr

theorem expand {L : ℝ} (hc : Prepaid z u v A B R f C)
    (hy : Profile Y r b) (hr : r ≤ L) (hA : b ≤ A) (hB : 0 ≤ B)
    (hS : singleMax z u A+(r-b) ≤ 1)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    Grant z u v (A+(L-b)) (B+b) (reward z u A B R L b f) (C+Y) := by
  have ha := award hc.1 hc.2 hy hS hn hz hz' hu hu'
  refine ⟨ha.1.enlarge (by linarith) le_rfl,?_⟩
  intro i j hj M hm T hi hT
  have he := ha.2 i j hj M hm T hi hT
  have hd := degree_le hn (insert j M) i
  rw [degree_insert hj hm] at hd
  dsimp only at he ⊢
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (total_nonneg _))
  have ht := rate_less hz hu hu' hy.range.1 hA hB hy.range.2 hr (degree M i) (by omega)
  rw [rate_eq,rate_eq] at ht
  unfold reward
  linarith only [ht]

end Bilayer.Triplet.Cluster.Marker.Exchange
