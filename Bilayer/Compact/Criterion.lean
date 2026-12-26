module

public import Bilayer.Compact.Combine
public import Bilayer.Tight.Stability

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Continuation from separately checked compact data -/

theorem combined_criterion (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    {U a b R Y K L : ℝ} (hz : 0 < z) (hq : q z = 5/18)
    (hD : 0 < (D:ℝ)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (htest : Test z U a b R Y K L)
    {v : List (ℕ × ℕ)}
    (hp : (bounded m (input v V) && checks c D (input v V) && accepted c origin V) = true)
    (hu : rate v (1/D) ≤ U) {A B : ℕ}
    (hsize : leftCost c D V ≤ A ∧ bondCost c D V ≤ B)
    (hA : cash A ≤ a) (hB : cash B ≤ b)
    {f : ℕ → ℕ} {r : ℕ}
    (hl : ∀ j ≤ m, LowBound c D (input v V) (imageP c D (input v V)) j (f j))
    (hr : tail c D m (input v V) ≤ r)
    (he : cash (expense f m r)/24 + Y*R < (D:ℝ)/48*R)
    (hg : (D:ℝ)/48 ≤ g) {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-K) := by
  have hg₀ : 0 < g := by linarith
  let t := (48*g)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have het : t⁻¹ = 48*g := inv_inv _
  have hmax : t ≤ 1/D := by
    unfold t
    rw [← one_div]
    exact one_div_le_one_div_of_le hD (by linarith)
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨hw,hv⟩,ho⟩ := hp
  refine stable_tight (u:=rate v) hn hz hg₀ ht het (within_expand hw) ha hb hR
    (he.trans_le (mul_le_mul_of_nonneg_right hg hR.le)) htest ?_ hψ
  intro s hst
  have ht' := hst.2.trans hmax
  have h : Range z s D := ⟨hz,hq,hD,hst.1.le,ht'⟩
  refine ⟨⟨rate_nonneg _ hst.1.le,(rate_mono v hst.1.le ht').trans hu⟩,
    control_input hs hc h v ho ((cash_mono hsize.1).trans hA) ((cash_mono hsize.2).trans hB),
    residual_joined hs hc h hst.1 ?_ hw hv hl hr⟩
  rw [mul_inv]
  ring

end Bilayer.Triplet.Cluster.Diagram.Compact
