module

public import Bilayer.Compact.Extract

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Charging the supplied polynomial and its unexpanded tail -/

def tail (c : Chart) (D m : ℕ) (V : Parts) := size (upper m (imageP c D V))
def lowCost (c : Chart) (D : ℕ) (V : Parts) (j : ℕ) := costAt D c V (imageP c D V) j

def expense (f : ℕ → ℕ) (m a : ℕ) := cumulative f (m+1) + 24*a

theorem residual_cost (hs : limited c) (hc : c.Fits n) (hr : Range z t D)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m V)
    (h : checks c D V) {f : ℕ → ℕ} {a : ℕ}
    (hl : ∀ j ≤ m, ∃ hints, lowCost c D V j hints ≤ f j) (ha : tail c D m V ≤ a) :
    total (residual g z (centre n z t (expand V))) ≤
      (Fintype.card (Rung n):ℝ) * (cash (expense f m a)/24) := by
  obtain ⟨hv,he⟩ := exact_image hs hc hr h
  have hm' := within_expand hm
  simp only [within,List.all_eq_true,decide_eq_true_eq] at hm'
  have h₁ := expansion ht n z (expand V) (expand (imageP c D V)) hm'
  rw [tail,size_expand,expand_upper] at ha
  rw [he,← Complex.ofReal_inv,hg,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_smul,smul_smul (24:ℂ) (2:ℂ),show (24:ℂ)*2 = 48 by norm_num,← smul_add, map_smul] at h₁
  have h₂ := congrArg total h₁
  rw [total_smul,Complex.norm_ofNat] at h₂
  have h₃ := (total_sum _ _).trans (sum_le_sum (s:=range (m+1))
    (f:=fun j => total (chunk n z t (expand V) (expand (imageP c D V)) j))
    (g:=fun j => (Fintype.card (Rung n):ℝ) * (2*cash (f j))) fun j hj => by
      obtain ⟨p,hp⟩ := hl j (Nat.le_of_lt_succ (mem_range.mp hj))
      exact (chunk_cost hs hc hr V (imageP c D V) j p).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cash_mono hp) (by norm_num))
          (by positivity)))
  simp only [← mul_sum,← cum_eq] at h₃
  have h₄ := ((total_strip _).trans (total_copies _)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hv.above' m).total_le.trans (cash_mono ha))
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ Fintype.card (Rung n)))
  have h₅ := h₂.le.trans (total_add _ _)
  rw [total_smul,Complex.norm_ofNat] at h₅
  have hh (a : ℕ) : cash (24*a) = 24*cash a := by simp [cash,mul_div_assoc]
  rw [residual,expense,cash_add,hh]
  linarith only [h₃,h₄,h₅]

end Bilayer.Triplet.Cluster.Diagram.Compact
