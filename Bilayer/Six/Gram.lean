module

public import Bilayer.Six.Product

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

def fits (r : Arm) : Bool := Lin.near r.a && Lin.near r.b && Lin.near r.c
def inside (A : List Arm) : Bool := A.all fits

theorem sites {r : Arm} (hr : fits r) : Near r.a ∧ Near r.b ∧ Near r.c := by
  simpa only [fits,Bool.and_eq_true,Lin.near_eq,and_assoc] using hr

def dot (r s : Arm) :=
  times r (times s (product r.a r.b r.c s.c s.a s.b))

def gram (A B : List Arm) : Lin := A.flatMap fun r => B.flatMap (dot r)

theorem dot_val (hn : 12 < side n) (hu : mass u = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hv : aligned z u) {r s : Arm} (hr : fits r) (hs : fits s) :
    val u (dot r s) = 𝔼 p, 3 * prodR ((r.weight g:ℂ) • r.spin u p)
      ((s.weight g:ℂ) • s.spin u p) := by
  obtain ⟨ha,hb,hc⟩ := sites hr
  obtain ⟨he,hf,hd⟩ := sites hs
  rw [dot,val_times,val_times,product_val hn hu ha hb hc hd he hf,
    T,mul_expect,mul_expect]
  refine expect_congr rfl fun p _ => ?_
  erw [scale_left,prodR_scale,Arm.spin,Arm.spin,triple,X_adj,
    ← three_axes hz (hv.scalar' _ _) (hv.scalar' _ _)]
  ring

variable {A B : List Arm}

theorem gram_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : inside A) (hb : inside B) :
    val u (gram A B) = 𝔼 p, 3 * prodR (bundle u p A) (bundle u p B) := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have hrow (r : Arm) (hr : fits r) : val u (B.flatMap (dot r)) =
      𝔼 p, 3 * prodR ((r.weight g:ℂ) • r.spin u p) (bundle u p B) := by
    induction B with
    | nil => simp [bundle]
    | cons s B ih =>
      simp only [inside,List.all_cons,Bool.and_eq_true] at hb
      rw [List.flatMap_cons,val_append,dot_val hn hu.1 hz hv hr hb.1,ih hb.2]
      simp only [bundle_cons,add_right,mul_add,expect_add_distrib]
  induction A with
  | nil => simp [gram,bundle,prodR_comm 0]
  | cons r A ih =>
    simp only [inside,List.all_cons,Bool.and_eq_true] at ha
    rw [gram,List.flatMap_cons,val_append,hrow r ha.1,← gram,ih ha.2]
    simp only [bundle_cons,add_left,mul_add,expect_add_distrib]

theorem gram_nonneg (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : inside A) : 0 ≤ val u (gram A A) := by
  rw [gram_val hn hg hu ha ha]
  exact expect_nonneg fun p _ => by rw [prodR_self]; exact mul_nonneg (by norm_num) (mass_nonneg _)

end Bilayer.Dynamic.Six
