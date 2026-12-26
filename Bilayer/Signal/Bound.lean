module

public import Bilayer.Signal.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Bounds for residual coefficients after cancellation -/

theorem prod_abs {w v : Wave P} {r : ℝ} (hw : prodR w w ≤ r) (hv : prodR v v ≤ r) :
    |prodR w v| ≤ r := by
  have h₁ := prodR_nn (w+v)
  have h₂ := prodR_nn (w-v)
  simp only [add_left,add_right,sub_left,sub_right,prodR_comm v w] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem one_abs {u : Wave P} (hu : mass u = 1) (i j : Site P) :
    |oneD u i j| ≤ 3 := by
  by_cases h : i = j
  · rw [h,oneD_self,hu]; norm_num
  have hi : perm i j (perm i j u) = u := by
    funext σ
    rw [perm_apply,perm_apply]
    exact congrArg u (by funext k; simp)
  have h' : prodR (perm i j u) (perm i j u) = 1 := by rw [perm_adj,hi,prodR_self,hu]
  obtain ⟨a,b⟩ := abs_le.mp (prod_abs (prodR_self u |>.trans hu).le h'.le)
  rw [oneD,avg,scalar_swap h,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,
    sub_right,add_right,prodR_self,hu]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scalar_sq {u : Wave P} (hu : mass u = 1) (i j : Site P) :
    prodR (scalar i j u) (scalar i j u) ≤ 9 := by
  by_cases h : i = j
  · subst j; simp only [scalar_eq,LinearMap.add_apply,one_apply_eq_self,add_left,add_right,prodR_self u,hu]; norm_num
  change twoD u i j i j ≤ _
  rw [twoD_self h,hu]
  linarith [(abs_le.mp (one_abs hu i j)).1]

theorem mean_abs {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {r : ℝ}
    (h : ∀ i, |f i| ≤ r) : |𝔼 i, f i| ≤ r :=
  abs_le.mpr ⟨le_expect univ_nonempty fun i _ => (abs_le.mp (h i)).1,
    expect_le univ_nonempty fun i _ => (abs_le.mp (h i)).2⟩

def rangeOf (j : ℕ) : ℤ := if j%2 = 1 then 3 else 9

variable {u : Wave (box n g)}

theorem obs_abs (hu : mass u = 1) (j : ℕ) : |obs u j| ≤ (rangeOf j:ℝ) := by
  rw [obs,rangeOf]
  split
  next h => subst j; norm_num
  split
  · push_cast
    exact mean_abs fun _ => one_abs hu _ _
  push_cast
  exact mean_abs fun _ => prod_abs (scalar_sq hu _ _) (scalar_sq hu _ _)

end Bilayer.Signal
