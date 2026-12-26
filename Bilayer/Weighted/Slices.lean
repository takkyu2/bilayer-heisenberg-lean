module

public import Bilayer.Weighted.Pack

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # The certificate for a coefficient is independent of the chosen units -/

def panels (L : Records) (V : Plan) (j : ℕ) : List Rows :=
  blocks (raw L) (realize sampleRate V) j

def Covered (c : Chart) (s : Units) (L : Records) (V : Plan) (j f : ℕ) :=
  ∃ T, Represents c (panels L V j) T ∧ amount s j T ≤ f

theorem panels_eq (s : Units) (L : Records) (V : Plan) (j : ℕ) :
    (panels L V j).flatten = Compact.low (raw L) (realize s V) j := by
  rw [panels,flatten_blocks]
  simp only [Compact.low,select_realize]

theorem Covered.bound {f : ℕ} (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (h : Covered c s L V j f) :
    total (chunk n z t (Compact.expand (raw L)) (runPlan s V) j) ≤
    (Fintype.card (Rung n):ℝ) * (2 * cash f) := by
  obtain ⟨T,hT,hf⟩ := h
  have he := hT hc hs hr.pos
  rw [panels_eq s] at he
  simp only [value,low_eq] at he
  rw [chunk,runPlan,← he,← map_smul,← map_smul]
  have hv := (valid_item hr n j T).trans (cash_mono hf)
  rw [val_item] at hv
  exact (total_strip _).trans ((total_copies _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity)))

def unpaid (s : Units) (m : ℕ) (V : Plan) := sumPlan s (later m V)

theorem unpaid_eq (s : Units) (m : ℕ) (V : Plan) :
    unpaid s m V = billSum (above m (runPlan s V)) := by
  rw [unpaid,← fee_eq',runPlan,runPlan,← expand_upper,later_realize]

theorem Ready.error (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    (hf : LocalMatch k F (lossAt m L)) {f : ℕ → ℕ} {a : ℕ}
    (hl : ∀ j ≤ m, Covered c s L (effect m k F L) j (f j))
    (ha : unpaid s m (effect m k F L) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (expense f m a)/24) := by
  obtain ⟨hv,he⟩ := h.effect_eq hs hc hr hf
  have hm' := within_expand hm
  simp only [within,List.all_eq_true,decide_eq_true_eq] at hm'
  have h₁ := expansion ht n z (Compact.expand (raw L)) (runPlan s (effect m k F L)) hm'
  rw [unpaid_eq] at ha
  rw [he,← Complex.ofReal_inv,hg,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_smul,smul_smul (24:ℂ) (2:ℂ),show (24:ℂ)*2 = 48 by norm_num,← smul_add, map_smul] at h₁
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ := (total_sum _ _).trans (sum_le_sum (s:=range (m+1))
    (f:=fun j => total (chunk n z t (Compact.expand (raw L)) (runPlan s (effect m k F L)) j))
    (g:=fun j => (Fintype.card (Rung n):ℝ) * (2*cash (f j))) fun j hj => by
      exact Covered.bound hs hc hr (hl j (Nat.le_of_lt_succ (mem_range.mp hj))))
  simp only [← mul_sum,← cum_eq] at h₃
  have h₄ := ((total_strip _).trans (total_copies _)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hv.above' m).total_le.trans (cash_mono ha))
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ Fintype.card (Rung n)))
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [residual,expense,cash_add,hh]
  linarith only [h₃,h₄,h₅]

end Bilayer.Triplet.Cluster.Diagram.Weighted
