module

public import Bilayer.Overlap.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Slices
/-! # Charge the retained terms after grouping the four-site matchings -/

def Priced (c : Chart) (s : Units) (L : Records) (V : Plan) (j f : ℕ) :=
  ∃ T, Represents c (panels L V j) T ∧ grouped s j T ≤ f

theorem Priced.bound {f : ℕ} (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (h : Priced c s L V j f) (ha : Same W V) :
    total (chunk n z t (Compact.expand (raw L)) (runPlan s W) j) ≤
    (Fintype.card (Rung n):ℝ) * (2 * cash f) := by
  obtain ⟨T,hT,hf⟩ := h
  have he := hT hc hs hr.pos
  rw [← ha.panels,panels_eq s] at he
  simp only [value,low_eq] at he
  rw [chunk,runPlan,← he,← map_smul,← map_smul]
  refine (total_strip _).trans ((total_copies _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)))
  rw [total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.nonneg]
  exact (grouped_bound hr j T).trans (cash_mono hf)

variable {k q : ℕ} {F : ℕ → Rows}

theorem error_grouped (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    (hf : LocalMatch k F (kernelPlan m L)) {f : ℕ → ℕ} {a : ℕ}
    (hl : ∀ j ≤ m, Priced c s L (retain m q (Slices.response m k F L)) j (f j))
    (ha : sumPlan s (reject m q (response' m k F L)) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (expense f m a)/24) := by
  obtain ⟨hv,he⟩ := response_valid h hs hc hr hf
  have h₁ := deduct ht hg hm he q
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ := (total_sum _ _).trans (sum_le_sum (s:=range (m+1))
    (f:=fun j => total (chunk n z t (Compact.expand (raw L)) (runPlan s (retain m q (response' m k F L))) j))
    (g:=fun j => (Fintype.card (Rung n):ℝ) * (2*cash (f j))) fun j hj => by
      exact Priced.bound hs hc hr (hl j (Nat.le_of_lt_succ (mem_range.mp hj)))
        ((keeps m k F L).retain m q))
  simp only [← mul_sum,← cum_eq] at h₃
  have h₄ := accounted hv ha
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [expense,cash_add,hh]
  linarith only [h₃,h₄,h₅]

end Bilayer.Triplet.Cluster.Diagram.Overlap
