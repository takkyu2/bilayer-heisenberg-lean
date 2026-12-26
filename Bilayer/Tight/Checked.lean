module

public import Bilayer.Tight.Region

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Pointwise verification in the whole coupling half-line -/

namespace Tilt

def audited (c : Chart) (A : Series) :=
  decide (sideFee c 277 A ≤ 54400000000 ∧ bondFee c 277 A ≤ 2711000000)

theorem certified {n : ℕ} {c : Chart} {A : Series} {v : List (ℕ × ℕ)}
    (hc : c.Fits n) (hn : 0 < n)
    (h₁ : (within 3 (full v A) && ready c 277 (full v A)) = true)
    (h₂ : errorFee c 277 3 (full v A) ≤ 3039600000000)
    (h₃ : audited c A) (h₄ : rate v (1/277) ≤ U)
    {g : ℝ} (hg : 277/48 ≤ g) {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-23/4) := by
  have hg₀ : 0 < g := by linarith
  let t := (48*g)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t⁻¹ = 48*g := inv_inv _
  have hmax : t ≤ 1/277 := by
    unfold t
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hw,hv⟩ := Bool.and_eq_true_iff.mp h₁
  have hr : covered c 0 A := by
    simp only [ready,Bool.and_eq_true,covered,full,List.all_append] at hv
    exact hv.1.1.1.1.2
  obtain ⟨hx,hy⟩ := of_decide_eq_true h₃
  have ha : cash (sideFee c 277 A) ≤ a :=
    (cash_mono hx).trans (by norm_num [a,cash,unit])
  have hb : cash (bondFee c 277 A) ≤ b :=
    (cash_mono hy).trans (by norm_num [b,cash,unit])
  have hd : cash (errorFee c 277 3 (full v A))/24 ≤ 12665/100000 :=
    (div_le_div_of_nonneg_right (cash_mono h₂) (by norm_num : (0:ℝ) ≤ 24)).trans
      (by norm_num [cash,unit])
  refine stable_tight (E:=12665/100000) (u:=rate v) hn pos hg₀ ht he hw (by norm_num [a])
    (by norm_num [b]) (by norm_num [R]) (by unfold R V; linarith) tested ?_ hX
  intro s hs
  have hu := hs.2.trans hmax
  have h : Range z₀ s 277 := ⟨pos,val,by norm_num,hs.1.le,by simpa using hu⟩
  refine ⟨⟨rate_nonneg _ hs.1.le,(rate_mono v hs.1.le hu).trans h₄⟩,control hc h hr v ha hb,?_⟩
  apply (error_le h hc hs.1 _ hw hv).trans
  · exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [mul_inv]
  ring

end Tilt

end Bilayer.Triplet.Cluster.Diagram
