module

public import Bilayer.Order.Transposition

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Complete graph estimate on the neighbours -/

theorem triangle_pair {i j k : Site P} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (v : Wave P) :
    prodR (dif i j v) (dif i k v) + prodR (dif i j v) (dif j k v) =
      prodR v (dif i j v) := by
  have h (i j k : Site P) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      2 * prodR (dif i j v) (dif i k v) =
        prodR v (dif i j v) + prodR v (dif i k v) - prodR v (dif j k v) := by
    have he := congrArg (prodR v) (dif_triangle a b c v)
    rw [add_right,← dif_adj i j v,← dif_adj i k v,prodR_comm (dif i k v),sub_right,add_right,← two_mul] at he
    exact he
  have h₁ := h i j k hij hik hjk
  have h₂ := h j i k hij.symm hjk hik
  rw [dif_comm j i] at h₂
  linarith

theorem two_rows {I : Type} [Fintype I] [DecidableEq I] (f : I → I → ℝ)
    (hs : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0)
    {i j : I} (h : i ≠ j)
    (hn : ∀ k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → 0 ≤ f k l) :
    2 * (∑ k, (f i k + f j k)) - 2 * f i j ≤ ∑ k, ∑ l, f k l := by
  let t := (univ.erase i).erase j
  have split (g : I → ℝ) : (∑ k, g k) = g i + g j + ∑ k ∈ t, g k := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (show j ∈ univ.erase i by simp [h.symm])]
    exact (add_assoc ..).symm
  have nn : 0 ≤ ∑ k ∈ t, ∑ l ∈ t, f k l := by
    refine sum_nonneg fun k hk => sum_nonneg fun l hl => ?_
    simp [t] at hk hl
    exact hn _ _ (Ne.symm hk.2) (Ne.symm hl.2) (Ne.symm hk.1) (Ne.symm hl.1)
  have row : (∑ k ∈ t, ∑ l, f k l) =
      (∑ k ∈ t, f i k) + (∑ k ∈ t, f j k) + ∑ k ∈ t, ∑ l ∈ t, f k l := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [split (f k),hs i k,hs j k]
  rw [split (fun k => ∑ l, f k l),row,sum_add_distrib,
    split (f i),split (f j),hz,hz,hs j i]
  linarith

variable {m : ℕ}

def allPairs (b : Fin m → Site P) (v : Wave P) : Wave P :=
  ∑ i, ∑ j, dif (b i) (b j) v

@[simp] theorem prodR_zero (v : Wave P) : prodR v 0 = 0 := by simp [prodR]
@[simp] theorem zero_prodR (v : Wave P) : prodR 0 v = 0 := by simp [prodR]

theorem clique_edge {b : Fin m → Site P} (hb : Function.Injective b) (v : Wave P)
    (i j : Fin m) :
    (2*m) * prodR (dif (b i) (b j) v) v ≤ prodR (dif (b i) (b j) v) (allPairs b v) := by
  by_cases h : i = j
  · simp [h]
  let y := dif (b i) (b j) v
  let f (k l : Fin m) := prodR y (dif (b k) (b l) v)
  let t := prodR v y
  have hp : f i j = 2 * t := dif_pair _ _ _ _
  have hq : ∀ k, f i k + f j k = t + (if k = i then t else 0) + if k = j then t else 0 := by
    intro k
    by_cases hi : k = i
    · subst k
      have he : f j i = f i j := by unfold f; rw [dif_comm (b j) (b i)]
      rw [he,hp,ite_eq_left rfl,ite_eq_right h,show f i i = 0 by simp [f]]
      ring
    by_cases hj : k = j
    · subst k
      rw [hp,ite_eq_right (Ne.symm h),ite_eq_left rfl,show f j j = 0 by simp [f]]
      ring
    rw [ite_eq_right hi,ite_eq_right hj,add_zero,add_zero]
    exact triangle_pair (hb.ne h) (hb.ne (Ne.symm hi)) (hb.ne (Ne.symm hj)) v
  have hh := two_rows f (fun a c => by unfold f; rw [dif_comm (b a) (b c)])
    (fun a => by simp [f]) h (fun _ _ a c d e => disjoint_nonneg (hb.ne a) (hb.ne c)
      (hb.ne d) (hb.ne e) v)
  simp only [hq,hp,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  simp only [allPairs,prodR_sum]
  rw [prodR_comm _ v]
  change 2*m*t ≤ ∑ k, ∑ l, f k l
  linarith

theorem clique {b : Fin m → Site P} (hb : Function.Injective b) (v : Wave P) :
    (2*m) * prodR v (allPairs b v) ≤ prodR (allPairs b v) (allPairs b v) := by
  rw [prodR_comm v]
  conv_lhs => arg 2; arg 1; unfold allPairs
  conv_rhs => arg 1; unfold allPairs
  simp only [sum_prodR,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => clique_edge hb v i j

theorem allPairs_nonneg (b : Fin m → Site P) (v : Wave P) :
    0 ≤ prodR v (allPairs b v) := by
  simp only [allPairs,prodR_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => dif_nonneg ..

end Bilayer.Order
