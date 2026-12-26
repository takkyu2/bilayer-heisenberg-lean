module

public import Bilayer.Six.Fifth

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

/-- Put the transposition on the far right. No commutation between the
three scalar bonds is assumed in this expression. -/
def line (w : Wave P) (a b i j c d x y : Site P) :=
  prodR (scalar a b w) (scalar i j (scalar c d (perm x y w)))

theorem read_line {z : ℂ} (hz : ‖z‖ = 1) {w : Wave P} (hw : aligned z w)
    (a b i j c d x y : Site P) :
    3 * prodR (weighted w i a b) (weighted (perm x y w) j c d) =
      line w a b i j c d x y := by
  rw [weighted,weighted,X_adj,line]
  exact three_axes hz (hw.scalar' _ _) ((hw.perm' _ _).scalar' _ _) _ _

theorem moved_spin (w : Wave P) (j c d x y : Site P) :
    perm x y (weighted w j c d) =
      weighted (perm x y w) (Equiv.swap x y j) (Equiv.swap x y c) (Equiv.swap x y d) := by
  have h : perm x y (scalar c d w) =
      scalar (Equiv.swap x y c) (Equiv.swap x y d) (perm x y w) := by
    rw [← mul_apply_eq_comp,scalar_move,mul_apply_eq_comp]
  rw [weighted,← mul_apply_eq_comp,perm_X,mul_apply_eq_comp,h,weighted]

theorem switch_eq {z : ℂ} (hz : ‖z‖ = 1) {w : Wave P} (hw : aligned z w)
    (i a b j c d x y : Site P) :
    switch w i a b j c d x y =
      line w a b i (Equiv.swap x y j) (Equiv.swap x y c) (Equiv.swap x y d) x y -
      line w a b i j c d x y := by
  rw [switch,comm,LinearMap.sub_apply,sub_right,mul_sub]
  change 3 * prodR _ (perm x y (weighted w j c d)) -
      3 * prodR _ (weighted (perm x y w) j c d) = _
  rw [moved_spin,read_line hz hw,read_line hz hw]

theorem switch_off {z : ℂ} (hz : ‖z‖ = 1) {w : Wave P} (hw : aligned z w)
    (i a b : Site P) {j c d x y : Site P}
    (hj : j ≠ x) (hj' : j ≠ y) (hc : c ≠ x) (hc' : c ≠ y) (hd : d ≠ x) (hd' : d ≠ y) :
    switch w i a b j c d x y = 0 := by
  rw [switch_eq hz hw,Equiv.swap_apply_of_ne_of_ne hj hj',
    Equiv.swap_apply_of_ne_of_ne hc hc',Equiv.swap_apply_of_ne_of_ne hd hd',sub_self]

end Bilayer.Dynamic.Six
