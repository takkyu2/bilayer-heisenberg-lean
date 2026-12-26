module

public import Bilayer.Weighted.Slices

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Connecting the weighted calculations to the branch of ground states -/

theorem gap_from_rows (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    {U a₀ b₀ R V₀ K J₀ G : ℝ} (hG : 0 < G)
    (hu₀ : Domain s z (1/(48*G))) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) (hR : 0 < R)
    (htest : Test z U a₀ b₀ R V₀ K J₀)
    {v' : List (ℕ × ℕ)}
    (hi : Ready c (initial c v')) (hp : Ready c L)
    (hm : bounded m (raw (complete c v' L)))
    (hu : rate v' s.limit ≤ U) {A B : ℕ}
    (hsize : sumPlan s (xs L) ≤ A ∧ sumPlan s (ws L) ≤ B)
    (hA : cash A ≤ a₀) (hB : cash B ≤ b₀)
    (hf : LocalMatch k F (lossAt m (complete c v' L)))
    {f : ℕ → ℕ} {r' : ℕ}
    (hl : ∀ j ≤ m, Covered c s (complete c v' L) (effect m k F (complete c v' L)) j (f j))
    (hr : unpaid s m (effect m k F (complete c v' L)) ≤ r')
    (he : cash (expense f m r')/24 + V₀*R < G*R)
    (hg : G ≤ g) {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-K) := by
  have hg₀ := hG.trans_le hg
  let t := (48*g)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have het : t⁻¹ = 48*g := inv_inv _
  have hmax : t ≤ s.limit := by
    unfold t
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity : 0 < 48*G)
      (mul_le_mul_of_nonneg_left hg (by norm_num))).trans hu₀.le
  refine stable_tight (u:=rate v') hn hu₀.pos hg₀ ht het (within_expand hm) ha hb hR
    (he.trans_le (mul_le_mul_of_nonneg_right hg hR.le)) htest ?_ hψ
  intro w hw
  have ht' := hw.2.trans hmax
  have h : Domain s z w := ⟨hu₀.pos,hu₀.val,hu₀.p,hu₀.qpos,hu₀.denom,hw.1.le,ht'⟩
  refine ⟨⟨rate_nonneg _ hw.1.le,(rate_mono v' hw.1.le ht').trans hu⟩,
    hp.profile hs hc h v' ((cash_mono hsize.1).trans hA) ((cash_mono hsize.2).trans hB),
    (hi.append hp).error hs hc h hw.1 ?_ hm hf hl hr⟩
  rw [mul_inv]
  ring

end Bilayer.Triplet.Cluster.Diagram.Weighted
