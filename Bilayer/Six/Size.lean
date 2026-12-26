module

public import Bilayer.Six.Gram
public import Bilayer.Signal.Bound

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

theorem between {x y : Wave P} {r : ℝ} (hx : prodR x x ≤ r) (hy : prodR y y ≤ r)
    (i j : Site P) : |prodR x (scalar i j y)| ≤ 3*r := by
  have h₁ := Signal.prod_abs hx hy
  by_cases he : i = j
  · rw [he,scalar_eq,LinearMap.add_apply,LinearMap.add_apply,one_apply_eq_self,
      add_right,add_right]
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith
  have hq : prodR (perm i j y) (perm i j y) ≤ r := by
    rw [perm_adj,← mul_apply_eq_comp,perm_sq,one_apply_eq_self]
    exact hy
  have h₂ := Signal.prod_abs hx hq
  rw [scalar_swap he,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,
    sub_right,add_right]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem triple_abs {w : Wave P} (hw : mass w = 1) (i j k l x y : Site P) :
    |triple w i j k l x y| ≤ 27 := by
  exact (between (Signal.scalar_sq hw i j) (Signal.scalar_sq hw x y) k l).trans (by norm_num)

theorem read_abs (hu : mass u = 1) (j : ℕ) : |read u j| ≤ 27 :=
  Signal.mean_abs fun _ => triple_abs hu _ _ _ _ _ _

def scale (j : ℕ) : ℤ := if j%2=0 then Signal.rangeOf (j/2) else 27

theorem name_abs (hu : mass u = 1) (j : ℕ) : |name u j| ≤ (scale j:ℝ) := by
  rw [name,scale]
  split
  · exact Signal.obs_abs hu _
  push_cast
  exact read_abs hu _

end Bilayer.Dynamic.Six
