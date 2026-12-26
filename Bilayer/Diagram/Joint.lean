module

public import Bilayer.Diagram.Support

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Fees for the permutation and for the open contraction

Multiplying the high-degree fees does not require enumerating those
terms. The contraction is applied to factors with disjoint roles at
the two endpoints, so the cheaper two-factor bound applies. -/

def permuted (A : Series) : Series :=
  A.map fun a => ⟨a.degree,crossed a.entries,a.fee⟩

def traced (A : Series) : Series :=
  A.map fun a => ⟨a.degree,contraction a.entries,6*a.fee/5+1⟩

variable {A B : Series} {c : Chart} {n D : ℕ} {z t : ℝ}

theorem calc_permuted (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (h : ∀ a ∈ A, usable c a.entries) :
    calcSum n z t (permuted A) = shift 0 (ex n) (calcSum n z t A) := by
  simp only [permuted,calcSum,List.map_map,comp_def,map_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [Layer.val,map_smul,read_crossed hc hz (h a ha)]

theorem Valid.permute (ha : Valid n z t A) (hc : c.Fits n) (hz : 0 < z)
    (h : ∀ a ∈ A, usable c a.entries) : Valid n z t (permuted A) := by
  intro e he
  obtain ⟨a,h₀,rfl⟩ := List.mem_map.mp he
  have ht := ha _ h₀
  simp only [Layer.val,total_smul,read_crossed hc hz (h a h₀),shift,total_pull] at ht ⊢
  exact ht

theorem calc_traced (hc : c.Fits n) (hz : 0 < z) (t : ℝ) (h : Double c A) :
    calcSum n z t (traced A) = trace z 0 (ex n) (calcSum n z t A) := by
  simp only [traced,calcSum,List.map_map,comp_def,map_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := double_iff.mp h _ ha
  simp only [Layer.val,map_smul,read_contraction hc hz h₁ h₂ h₃]

theorem multi_trace (h : Range z t D) {x y : BellVec n}
    (hi : Filled 0 x) (hj : Clear (ex n) x) (hx : Isotropic x)
    (hi' : Clear 0 y) (hj' : Filled (ex n) y) :
    total (trace z 0 (ex n) (x*y)) ≤ 6/5 * (total x * total y) := by
  have he : trace z 0 (ex n) (x*y) =
      (-2:ℂ) • away 0 (pairOp z 0 (ex n) (x*y)) := by
    rw [trace,LinearMap.smul_apply,pair_return h.pos (east_ne n) (hi.mul y)
      (hj'.mul_right x),smul_smul]
    congr 1; ring
  have hl := (match_prod h.pos (east_ne n) hi hj hx hi' hj').1
  rw [he,total_smul,norm_neg,Complex.norm_ofNat]
  rw [h.val] at hl
  linarith only [hl]

theorem mark_left (n : ℕ) (z t : ℝ) {a : Layer} (h : occupied 0 a.entries) :
    Filled (0 : Rung n) (a.val n z t) := by
  have he := filled_read n z 0 h
  rw [map_zero] at he
  rw [Filled,Layer.val,map_smul,he]

theorem mark_right (n : ℕ) (z t : ℝ) {a : Layer} (h : occupied east a.entries) :
    Filled (ex n) (a.val n z t) := by
  rw [Filled,Layer.val,map_smul,show hit (ex n) (read n z a.entries) = _ from filled_read n z east h]

theorem valid_trace_mul (h : Range z t D) (hc : c.Fits n)
    (ga : Good c 0 east A) (gb : Good c east 0 B)
    (ha : Valid n z t A) (hb : Valid n z t B) : Valid n z t (traced (multiply A B)) := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := double_iff.mp (double_multiply ga gb) d hd
  obtain ⟨a,ia,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨b,ib,rfl⟩ := List.mem_map.mp hd
  obtain ⟨⟨h₄,h₅⟩,h₆⟩ := good_iff.mp ga a ia
  obtain ⟨⟨h₇,h₈⟩,h₉⟩ := good_iff.mp gb b ib
  have ca : Clear (ex n) (a.val n z t) := by
    have he := clear_read hc z east (Or.inr rfl) h₄ h₆
    rw [Clear,Layer.val,map_smul,show hit (ex n) (read n z a.entries) = 0 from he,smul_zero]
  have cb : Clear 0 (b.val n z t) := by
    have he := clear_read hc z 0 (Or.inl rfl) h₇ h₉
    rw [map_zero] at he
    rw [Clear,Layer.val,map_smul,he,smul_zero]
  have hx := read_iso h.pos n a.entries
  have hy : Isotropic (a.val n z t) :=
    ⟨by rw [Layer.val,map_smul,hx.1],fun k => by rw [Layer.val,map_smul,hx.2 k]⟩
  let f := productFee a.fee b.fee
  change total (((t:ℂ)^(both a b).degree) • read n z (contraction (both a b).entries)) ≤
    cash (6*f/5+1)
  rw [read_contraction hc h.pos h₁ h₂ h₃,← map_smul,← Layer.val,val_both]
  have hu := multi_trace h (mark_left n z t h₅) ca hy cb (mark_right n z t h₈)
  have hp : total (a.val n z t) * total (b.val n z t) ≤ cash f :=
    (mul_le_mul (ha a ia) (hb b ib) (total_nonneg _) (cash_nonneg _)).trans (cash_product ..)
  refine hu.trans ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans ?_)
  have hs := safe_div (6*f) 5 (by norm_num)
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hs
  exact (le_of_eq (by unfold cash; ring : 6/5 * cash f = (6*(f:ℝ)/5) / unit)).trans
    (div_le_div_of_nonneg_right hs unit_pos.le)

end Bilayer.Triplet.Cluster.Diagram
