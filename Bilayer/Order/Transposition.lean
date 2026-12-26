module

public import Bilayer.Order.Isotropy

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Exclusion identities for spin one half -/

theorem prodR_sum {I : Type} (s : Finset I) (v : Wave P) (w : I → Wave P) :
    prodR v (∑ i ∈ s, w i) = ∑ i ∈ s, prodR v (w i) := by
  simp only [prodR,pairing,Finset.sum_apply (M:=fun _ : Config P => ℂ),mul_sum,Complex.re_sum]
  exact sum_comm

theorem sum_prodR {I : Type} (s : Finset I) (w : I → Wave P) (v : Wave P) :
    prodR (∑ i ∈ s, w i) v = ∑ i ∈ s, prodR (w i) v := by
  rw [prodR_comm,prodR_sum]
  exact sum_congr rfl fun _ _ => prodR_comm ..

theorem prodR_nn (v : Wave P) : 0 ≤ prodR v v := by rw [prodR_self]; exact mass_nonneg _

def perm (i j : Site P) : Op P where
  toFun v σ := v (σ ∘ Equiv.swap i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dif (i j : Site P) : Op P := 1 - perm i j

theorem perm_apply (i j : Site P) (v : Wave P) (σ : Config P) :
    perm i j v σ = v (σ ∘ Equiv.swap i j) := rfl

theorem dif_apply (i j : Site P) (v : Wave P) : dif i j v = v - perm i j v := rfl

theorem dif_comm (i j : Site P) : dif i j = dif j i := by
  apply LinearMap.ext; intro v; funext σ
  simp only [dif_apply,Pi.sub_apply,perm_apply,Equiv.swap_comm j i]

@[simp] theorem dif_self (i : Site P) (v : Wave P) : dif i i v = 0 := by
  rw [dif_apply,show perm i i v = v from funext fun σ => by simp [perm_apply],sub_self]

theorem dif_adj (i j : Site P) (v w : Wave P) :
    prodR (dif i j v) w = prodR v (dif i j w) := by
  rw [dif_apply,dif_apply,sub_left,sub_right]
  congr 1
  simp only [prodR,pairing,Complex.re_sum,perm_apply]
  refine Fintype.sum_equiv (pre (Equiv.swap i j)) _ _ fun σ => ?_
  rw [pre_apply, show (σ ∘ Equiv.swap i j) ∘ Equiv.swap i j = σ from
    funext fun _ => by simp]

theorem dif_sq (i j : Site P) (v : Wave P) :
    dif i j (dif i j v) = dif i j v + dif i j v := by
  funext σ
  simp only [dif_apply,Pi.sub_apply,Pi.add_apply,perm_apply]
  rw [show (σ ∘ Equiv.swap i j) ∘ Equiv.swap i j = σ from funext fun _ => by simp]
  ring

theorem dif_pair (i j : Site P) (v w : Wave P) :
    prodR (dif i j v) (dif i j w) = 2 * prodR v (dif i j w) := by
  rw [dif_adj,dif_sq,add_right,two_mul]

theorem dif_nonneg (i j : Site P) (v : Wave P) : 0 ≤ prodR v (dif i j v) := by
  have h := prodR_nn (dif i j v)
  rwa [dif_pair, mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ)<2)] at h

theorem dif_cost (i j : Site P) (v : Wave P) :
    prodR v (dif i j v) = mass v - swapCost v i j := by
  rw [dif_apply,sub_right,prodR_self]
  simp only [prodR,perm_apply,pairing,swapCost,Complex.re_sum]

section
variable {i j k l : Site P}

theorem dif_disjoint (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (v : Wave P) :
    dif i j (dif k l v) = dif k l (dif i j v) := by
  funext σ
  simp only [dif_apply,Pi.sub_apply,perm_apply]
  have he : (σ ∘ Equiv.swap i j) ∘ Equiv.swap k l = (σ ∘ Equiv.swap k l) ∘ Equiv.swap i j := by
    funext r
    by_cases h : r = i
    · simp [h,Equiv.swap_apply_of_ne_of_ne hik hil,Equiv.swap_apply_of_ne_of_ne hjk hjl]
    by_cases h' : r = j
    · simp [h',Equiv.swap_apply_of_ne_of_ne hik hil,Equiv.swap_apply_of_ne_of_ne hjk hjl]
    by_cases a : r = k
    · simp [a,Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
    by_cases a' : r = l
    · simp [a',Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
    simp [Equiv.swap_apply_of_ne_of_ne a a',Equiv.swap_apply_of_ne_of_ne h h']
  rw [he]
  ring

theorem disjoint_nonneg (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (v : Wave P) :
    0 ≤ prodR (dif i j v) (dif k l v) := by
  have h := dif_nonneg k l (dif i j v)
  rw [← dif_disjoint hik hil hjk hjl,dif_pair,← dif_adj] at h
  linarith

theorem swap3 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (σ : Config P) :
    (σ ∘ Equiv.swap i k) ∘ Equiv.swap i j = (σ ∘ Equiv.swap i j) ∘ Equiv.swap j k := by
  funext r
  by_cases h : r = i
  · simp [h,Equiv.swap_apply_of_ne_of_ne hij hik,Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  by_cases h' : r = j
  · simp [h',Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  by_cases a : r = k
  · simp [a,Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  simp [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne h a,
    Equiv.swap_apply_of_ne_of_ne h' a]

theorem dif_triangle (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : Wave P) :
    dif i j (dif i k v) + dif i k (dif i j v) = dif i j v + dif i k v - dif j k v := by
  funext σ
  simp only [dif_apply,Pi.sub_apply,Pi.add_apply,perm_apply]
  by_cases h : σ i = σ j
  · rw [swap3 hij hik hjk, show σ ∘ Equiv.swap i j = σ from funext (Equiv.apply_swap_eq_self h)]
    ring
  by_cases h' : σ i = σ k
  · rw [swap3 hik hij hjk.symm,Equiv.swap_comm k j,
      show σ ∘ Equiv.swap i k = σ from funext (Equiv.apply_swap_eq_self h')]
    ring
  have ha : σ j = σ k := by revert h h'; cases σ i <;> cases σ j <;> cases σ k <;> simp
  have he : (σ ∘ Equiv.swap i j) i = (σ ∘ Equiv.swap i j) k := by
    simp [ha,Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hf : (σ ∘ Equiv.swap i k) i = (σ ∘ Equiv.swap i k) j := by
    simp [ha,Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  rw [show (σ ∘ Equiv.swap i j) ∘ Equiv.swap i k = σ ∘ Equiv.swap i j from
        funext (Equiv.apply_swap_eq_self he),
      show (σ ∘ Equiv.swap i k) ∘ Equiv.swap i j = σ ∘ Equiv.swap i k from
        funext (Equiv.apply_swap_eq_self hf),
      show σ ∘ Equiv.swap j k = σ from funext (Equiv.apply_swap_eq_self ha)]
  ring

end
end Bilayer.Order
