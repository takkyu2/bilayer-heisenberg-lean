module

public import Bilayer.Slices.Remainder

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # Independent upper bounds on the two parts of the residual -/

variable {k q : ℕ} {F : ℕ → Rows}

theorem error (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    (hf : LocalMatch k F (kernelPlan m L)) {f : ℕ → ℕ} {a : ℕ}
    (hl : ∀ j ≤ m, Covered c s L (retain m q (response m k F L)) j (f j))
    (ha : sumPlan s (reject m q (response m k F L)) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (expense f m a)/24) := by
  obtain ⟨hv,he⟩ := response_eq h hs hc hr hf
  have h₁ := deduct ht hg hm he q
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ := (total_sum _ _).trans (sum_le_sum (s:=range (m+1))
    (f:=fun j => total (chunk n z t (Compact.expand (raw L)) (runPlan s (retain m q (response m k F L))) j))
    (g:=fun j => (Fintype.card (Rung n):ℝ) * (2*cash (f j))) fun j hj => by
      exact Covered.bound hs hc hr (hl j (Nat.le_of_lt_succ (mem_range.mp hj))))
  simp only [← mul_sum,← cum_eq] at h₃
  have h₄ := accounted hv ha
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [expense,cash_add,hh]
  linarith only [h₃,h₄,h₅]

end Bilayer.Triplet.Cluster.Diagram.Slices
