module

public import Bilayer.Six.Displaced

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

def data5 (w : Wave P) (i j : Site P) :=
  prodR (L w (L w (X i w))) (L w (L w (L w (X j w))))

theorem data_five (w : Wave P) (i j : Site P) :
    data w i j 5 = data5 w i j / 4 := by
  rw [data5,data,pow_succ',pow_succ',pow_succ',pow_two,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← L_symm,← L_symm]
  rfl

theorem five_displaced (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (a : Addr) (p : Pose n) :
    3 * prodR (bundle u p (treeAt a)) (L u (bundle u p tree)) =
      1728 * data u (view p a) p.2 5 := by
  erw [treeAt_eq hn hg hu,read_tree hn hg hu,L_scale,scale_left,prodR_scale,data_five,data5]
  ring

def cost (u : Wave (box n g)) (p : Pose n) (A B : List Arm) :=
  3 * prodR (bundle u p A) (L u (bundle u p B))

theorem cost_symm (u : Wave (box n g)) (p : Pose n) (A B : List Arm) :
    cost u p A B = cost u p B A := by
  rw [cost,cost,L_symm,prodR_comm]

theorem cost_nonneg (hu : Ground (box n g) u) (p : Pose n) (A : List Arm) :
    0 ≤ cost u p A A := mul_nonneg (by norm_num) (E_nonneg hu _)

theorem cost_avg (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (a : Addr) :
    (𝔼 p : Pose n, cost u p (treeAt a) tree) = 1728 * around u 5 a := by
  rw [around,mul_expect]
  exact expect_congr rfl fun p _ => five_displaced hn hg hu a p

def weighted (w : Wave P) (i a b : Site P) := X i (scalar a b w)

def switch (w : Wave P) (i a b j c d x y : Site P) :=
  3 * prodR (weighted w i a b) (comm (perm x y) (X j * scalar c d) w)

theorem energy_pair {w : Wave P} (hw : Ground P w) (i a b j c d : Site P) :
    6 * prodR (weighted w i a b) (L w (weighted w j c d)) =
      ∑ e : RP.Link P, P.w e.2 * switch w i a b j c d (src e) (dst e) := by
  have h := congrArg (fun v => 3 * prodR (weighted w i a b) v) (double_L hw (X j * scalar c d))
  change 3 * prodR (weighted w i a b) ((2:ℂ) • L w (weighted w j c d)) = _ at h
  have h₀ : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
  rw [h₀,prodR_scale,← mul_assoc,show (3:ℝ)*2=6 by norm_num] at h
  rw [h,deriv,LinearMap.sum_apply,prodR_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [LinearMap.smul_apply,prodR_scale,switch,bond]
  ring

end Bilayer.Dynamic.Six
