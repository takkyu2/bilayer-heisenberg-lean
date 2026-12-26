module

public import Bilayer.Fourth.Compose
public import Bilayer.Dynamic.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open scoped BigOperators
open Dynamic.Lin
variable {u : Wave (box n g)}
variable {a b c d e f x : Addr}


/-! # Taking the squared norm by an integer list of products -/

def Arm.check (r : Arm) :=
  near r.a && near r.b && near r.c && decide (home = r.a ∨ home = r.b ∨ home = r.c)

def ok (A : List Arm) := A.all Arm.check

theorem check_tree : ok tree = true := by decide +kernel

theorem checked {r : Arm} (hr : r.check = true) :
    Near r.a ∧ Near r.b ∧ Near r.c ∧ shares home r.a r.b r.c := by
  simpa only [Arm.check,shares,Bool.and_eq_true,decide_eq_true_eq,near_eq,and_assoc] using hr

def times (r : Arm) (A : Lin) : Lin :=
  A.map fun t => (t.1,t.2.1+r.height,r.coeff*t.2.2)

theorem val_times (r : Arm) (A : Lin) : val u (times r A) = r.weight g * val u A := by
  induction A with
  | nil => simp [times]
  | cons a A ih =>
    rw [val_cons,mul_add,← ih]
    simp only [times,List.map_cons,val_cons,Arm.weight,Int.cast_mul,pow_add]
    ring

def pair (r s : Arm) :=
  times r (times s (combined r.a r.b r.c s.c s.a s.b))

def cross (A B : List Arm) : Lin := A.flatMap fun r => B.flatMap (pair r)

theorem read_pair (hn : 12 < side n) (hu : Ground (box n g) u) {z : ℂ} (hz : ‖z‖ = 1)
    (hv : aligned z u) {r s : Arm} (hr : r.check = true) (hs : s.check = true) :
    Matches u (pair r s) (fun p =>
      3 * prodR ((r.weight g:ℂ) • r.spin u p) ((s.weight g:ℂ) • s.spin u p)) := by
  obtain ⟨ha,hb,hc,ht⟩ := checked hr
  obtain ⟨he,hf,hd,ht'⟩ := checked hs
  have hh : shares home s.c s.a s.b := by
    rcases ht' with h|h|h <;> simp [shares,h]
  have h := read_product hn hu.1 hz hv ht hh ha hb hc hd he hf
  unfold Matches at h ⊢
  rw [pair,val_times,val_times,h,mul_expect,mul_expect]
  refine expect_congr rfl fun p _ => ?_
  rw [scale_left,prodR_scale,Arm.spin,Arm.spin]
  ring

variable {A B : List Arm}
theorem read_cross (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : ok A = true) (hb : ok B = true) :
    Matches u (cross A B) (fun p => 3 * prodR (bundle u p A) (bundle u p B)) := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have hrow (r : Arm) (hr : r.check = true) : Matches u (B.flatMap (pair r))
      (fun p => 3 * prodR ((r.weight g:ℂ) • r.spin u p) (bundle u p B)) := by
    induction B with
    | nil => simp [Matches,bundle]
    | cons s B ih =>
      simp only [ok,List.all_cons,Bool.and_eq_true] at hb
      simp only [List.flatMap_cons,bundle_cons,add_right,mul_add]
      exact Matches.add (read_pair hn hu hz hv hr hb.1) (ih hb.2)
  induction A with
  | nil => simp [Matches,cross,bundle,prodR_comm 0]
  | cons r A ih =>
    simp only [ok,List.all_cons,Bool.and_eq_true] at ha
    simp only [cross,List.flatMap_cons,bundle_cons,add_left,mul_add]
    exact Matches.add (hrow r ha.1) (ih ha.2)

theorem around_four (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    val u (cross tree tree) = 1728 * around u 4 home := by
  have h := read_cross hn hg hu check_tree check_tree
  unfold Matches at h
  rw [h,around,mul_expect]
  simp only [view_home,measure_four hn hg hu]


end Bilayer.Dynamic.Fourth
