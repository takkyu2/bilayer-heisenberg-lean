module

public import Bilayer.Dynamic.Bracket

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Testing a commutator against one spin -/

variable {i j k l r : Site P} {u : Wave P} {z : ℂ}

theorem comm_negative (A B : Op P) : comm A (-B) = -comm A B := by
  rw [comm,comm,negL,negR]; abel

theorem comm_quiet (h : i ≠ j) (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l) :
    comm (perm k l) (current i j) = 0 := by
  rw [cross_X h,comm_sub,comm,comm,((quiet_T a b).mul_right (quiet_R c d)).eq,
    ((quiet_R a b).mul_right (quiet_T c d)).eq,sub_self,sub_self,sub_self]

def checkEdge {A : Type} [DecidableEq A] (D : A → A → ℝ) (F : A → A → A → A → ℝ)
    (r i j k l : A) :=
  let direct := 2*(D r i-D r j)
  let path := fun i j k => F r k i j-F r j i k
  if j=k then (if i=l then direct else path i j l)
  else if j=l then (if i=k then direct else path i j k)
  else if i=k then -path j i l
  else if i=l then -path j i k
  else 0

theorem test_own (hz : ‖z‖ = 1) (hu : aligned z u) (i j r : Site P) :
    3 * prodR u (X r ((comm (perm i j) (current i j)) u)) =
      2*(oneD u r i - oneD u r j) := by
  simp only [comm_own,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,add_right,
    sub_right,oneD,avg]
  linarith only [three_axes hz hu hu r i,three_axes hz hu hu r j]

theorem test_path (hz : ‖z‖ = 1) (hu : aligned z u)
    (h : i ≠ j) (g : i ≠ k) (f : j ≠ k) (r : Site P) :
    3 * prodR u (X r ((comm (perm j k) (current i j)) u)) =
      twoD u r k i j - twoD u r j i k := by
  simp only [comm_path h g f,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,sub_right,
    twoD,scalar_adj r k u,scalar_adj r j u]
  linarith only [three_axes hz hu (hu.scalar' i j) r k,three_axes hz hu (hu.scalar' i k) r j]

theorem negR_prod (v w : Wave P) : prodR v (-w) = -prodR v w := by simp [prodR,pairing]

theorem test_edge (hz : ‖z‖ = 1) (hu : aligned z u)
    (h : i ≠ j) (t : k ≠ l) (r : Site P) :
    3 * prodR u (X r ((comm (perm k l) (current i j)) u)) =
      checkEdge (oneD u) (twoD u) r i j k l := by
  unfold checkEdge
  dsimp only
  split
  next e =>
    subst k
    split
    next e => subst l; rw [perm_comm]; exact test_own hz hu _ _ _
    next e => exact test_path hz hu h e t _
  next hjk =>
    split
    next e =>
      subst l
      split
      next e => subst k; exact test_own hz hu _ _ _
      next e => rw [perm_comm]; exact test_path hz hu h e t.symm _
    next hjl =>
      split
      next e =>
        subst k
        rw [current_swap,comm_negative,LinearMap.neg_apply,map_neg,negR_prod,mul_neg,
          test_path hz hu h.symm hjl t]
      next hik =>
        split
        next e =>
          subst l
          rw [perm_comm,current_swap,comm_negative,LinearMap.neg_apply,map_neg,negR_prod,mul_neg,
            test_path hz hu h.symm hjk t.symm]
        next hil => simp [comm_quiet h hik hil hjk hjl,prodR,pairing]

end Bilayer.Dynamic
