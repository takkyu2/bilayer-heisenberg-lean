module

public import Bilayer.Gates.Deep.Scheme
public import Bilayer.Blend.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}

namespace Deep
open Blend

variable {L : Records} {K : List ℕ} {cfg : ℕ → Rows} {k : ℕ} {F : ℕ → Rows}

def schedule (K : List ℕ) (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  scheme K k F (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))

theorem keeps_schedule (K : List ℕ) (m k : ℕ) (F : ℕ → Rows) (L : Records) :
    Same (schedule K m k F L) (Slices.response m k F L) :=
  compose (same_scheme K k F _ _ _) (keeps m k F L)

theorem checked_schedule (hd : allowed c K) (h : Ready c L) (hs : limited c)
    (hc : c.Fits n) (hr : Domain s z t) (hf : LocalMatch k F (kernelPlan m L)) :
    Valid n z t (runPlan s (schedule K m k F L)) ∧
    copies n (calcSum n z t (runPlan s (schedule K m k F L))) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L))) := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  refine ⟨paid_iff.mp (pay_scheme hc hr hd (side_reprice (side_bands ha m))
    (side_reprice (side_bands hb m)) (span_reprice (span_bands hw m))
    (paid_reprice hr _ _) (paid_reprice hr _ _) (paid_reprice hr _ _) k F),?_⟩
  have he := (response_valid h hs hc hr hf).2
  rw [calc_eq, response'] at he
  rw [calc_eq, schedule, same_value (same_scheme K k F _ _ _)]
  exact he

theorem small_error (hd : allowed c K) (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    {k q f a : ℕ} {F : ℕ → Rows}
    (hf : LocalMatch k F (kernelPlan m L))
    (hl : ∀ j ≤ m, Represents c (panels L (retain m q (Slices.response m k F L)) j) (cfg j))
    (hp : Billed s cfg m f) (ha : sumPlan s (reject m q (schedule K m k F L)) ≤ a) :
    total (residual g z (centre n z t (Compact.expand (raw L)))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (f+24*a)/24) := by
  obtain ⟨hv,he⟩ := checked_schedule hd h hs hc hr hf
  have h₁ := deduct ht hg hm he q
  rw [Blend.sum_eq hs hc hr.pos hl ((keeps_schedule K m k F L).retain m q)] at h₁
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ : total (stripVac (copies n (series n z t cfg m))) ≤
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

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
