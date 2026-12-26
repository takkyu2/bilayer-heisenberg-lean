module

public import Bilayer.Order.Clique

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Star inequality by sums of squares

Write D = 5 - A where A is the sum of the five centre transpositions.
F = D (6 - D) is half of allPairs. We use
20 A(A+1) = F(F-5) + A² (F + 4 (6-D)).
The proof only uses real quadratic forms. -/

section
variable {m : ℕ}

def spokes (a : Site P) (b : Fin m → Site P) (v : Wave P) :=
  ∑ i, dif a (b i) v

variable {a : Site P} {b : Fin m → Site P}

theorem spokes_adj (a : Site P) (b : Fin m → Site P) (v w : Wave P) :
    prodR (spokes a b v) w = prodR v (spokes a b w) := by
  simp only [spokes,sum_prodR,prodR_sum,dif_adj]

theorem spokes_sub (a : Site P) (b : Fin m → Site P) (v w : Wave P) (t : ℝ) :
    spokes a b ((t:ℂ) • v - w) = (t:ℂ) • spokes a b v - spokes a b w := by
  simp only [spokes,map_sub,map_smul,smul_sum,sum_sub_distrib]

theorem spokes_diag (ha : ∀ i, a ≠ b i) (hb : Function.Injective b)
    (v w : Wave P) (i j : Fin m) :
    prodR (dif a (b i) v) (dif a (b j) w) + prodR (dif a (b j) v) (dif a (b i) w) =
      prodR v (dif a (b i) w) + prodR v (dif a (b j) w) -
      prodR v (dif (b i) (b j) w) + if i = j then 2 * prodR v (dif a (b i) w) else 0 := by
  by_cases h : i = j
  · simp [h,dif_pair]; ring
  rw [ite_eq_right h,add_zero,dif_adj,dif_adj a (b j) v,← add_right,
    dif_triangle (ha i) (ha j) (hb.ne h),sub_right,add_right]

theorem spokes_pair (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v w : Wave P) :
    prodR v (allPairs b w) =
      2 * (m+1) * prodR v (spokes a b w) - 2 * prodR (spokes a b v) (spokes a b w) := by
  have he := sum_congr (s₁:=univ) rfl (fun i _ => sum_congr (s₁:=univ) rfl
    (fun j _ => spokes_diag ha hb v w i j))
  simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum] at he
  rw [sum_comm (f:=fun i j => prodR (dif a (b j) v) (dif a (b i) w))] at he
  simp only [spokes,allPairs,sum_prodR,prodR_sum]
  rw [sum_comm (f:=fun i j => prodR (dif a (b j) v) (dif a (b i) w))]
  linarith

end

variable {a : Site P} {b : Fin 5 → Site P}

theorem spokes_quadratic (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    prodR (spokes a b v) (spokes a b v) ≤ 6 * prodR v (spokes a b v) := by
  have h := allPairs_nonneg b v
  rw [spokes_pair ha hb] at h
  norm_num at h
  linarith

theorem spokes_six (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    prodR v (spokes a b v) ≤ 6 * prodR v v := by
  have h := prodR_nn (((6:ℝ):ℂ) • v - spokes a b v)
  simp only [sub_left,sub_right,prodR_scale,scale_left,spokes_adj a b v v] at h
  linarith [spokes_quadratic ha hb v]

theorem spokes_lower (ha : ∀ i, a ≠ b i) (hb : Function.Injective b) (v : Wave P) :
    0 ≤ 30 * prodR v v - 5 * prodR v (spokes a b v) - prodR v (allPairs b v) / 2 := by
  have h := clique hb v
  rw [spokes_pair ha hb v v,spokes_pair ha hb (allPairs b v) v,spokes_adj a b (allPairs b v),
    prodR_comm (allPairs b v) (spokes a b v),prodR_comm (allPairs b v),
    spokes_pair ha hb (spokes a b v),spokes_pair ha hb (spokes a b (spokes a b v))] at h
  have h₁ := spokes_quadratic ha hb (((5:ℝ):ℂ) • v - spokes a b v)
  have h₂ := spokes_six ha hb (((5:ℝ):ℂ) • v - spokes a b v)
  simp only [spokes_sub,sub_left,sub_right,scale_left,prodR_scale] at h₁ h₂
  rw [spokes_pair ha hb]
  simp only [spokes_adj a b (spokes a b (spokes a b v)) (spokes a b v),
    ← spokes_adj a b v (spokes a b v),spokes_adj a b v v,
    prodR_comm (spokes a b (spokes a b v)) (spokes a b v)] at *
  norm_num at h h₁ h₂ ⊢
  linarith

end Bilayer.Order
