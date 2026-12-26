module

public import Bilayer.Blend.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {R : ℕ → Rows}

theorem sum_eq (hs : limited c) (hc : c.Fits n) (hz : 0 < z)
    (hl : ∀ j ≤ m, Represents c (panels L V j) (R j)) (he : Same W V)
    (s : Units) (t : ℝ) :
    ∑ j ∈ range (m+1), chunk n z t (Compact.expand (raw L)) (runPlan s W) j =
      stripVac (copies n (series n z t R m)) := by
  rw [series,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := hl j (Nat.le_of_lt_succ (mem_range.mp hj)) hc hs hz
  rw [← he.panels,panels_eq s] at h
  simp only [value,low_eq] at h
  rw [map_smul,map_smul,value,h]
  rfl

theorem error_of_bills (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    {k q f a : ℕ} {F : ℕ → Rows}
    (hf : LocalMatch k F (kernelPlan m L))
    (hl : ∀ j ≤ m, Represents c (panels L (retain m q (Slices.response m k F L)) j) (R j))
    (hp : Billed s R m f) (ha : sumPlan s (reject m q (response' m k F L)) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (f+24*a)/24) := by
  obtain ⟨hv,he⟩ := response_valid h hs hc hr hf
  have h₁ := deduct ht hg hm he q
  rw [sum_eq hs hc hr.pos hl ((keeps m k F L).retain m q)] at h₁
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ : total (stripVac (copies n (series n z t R m))) ≤
      (Fintype.card (Rung n):ℝ) * (2*cash f) :=
    (total_strip _).trans ((total_copies _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (interpolated hr (ht.trans_le hr.le) (fun j hj => hp j hj hr)) (by norm_num)) (by positivity)))
  have h₄ := accounted hv ha
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [cash_add,hh]
  linarith only [h₃,h₄,h₅]

theorem error (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    {k q f a : ℕ} {F : ℕ → Rows}
    (hf : LocalMatch k F (kernelPlan m L))
    (hl : ∀ j ≤ m, Represents c (panels L (retain m q (Slices.response m k F L)) j) (R j))
    (hp : Charged s R m f) (ha : sumPlan s (reject m q (response' m k F L)) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (f+24*a)/24) :=
  error_of_bills h hs hc hr ht hg hm hf hl (billed_of_charged hp) ha

end Bilayer.Triplet.Cluster.Diagram.Blend
