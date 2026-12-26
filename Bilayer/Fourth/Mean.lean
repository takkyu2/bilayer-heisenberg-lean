module

public import Bilayer.Fourth.Form
public import Bilayer.Dynamic.Linear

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


/-! # Expressing local scalar products by integer lists after spatial averaging -/

def Matches (u : Wave (box n g)) (A : Lin) (h : Pose n → ℝ) : Prop :=
  val u A = 𝔼 p, h p

namespace Matches

variable {A B : Lin} {h k : Pose n → ℝ}

theorem add (ha : Matches u A h) (hb : Matches u B k) :
    Matches u (A ++ B) (fun p => h p + k p) := by
  unfold Matches at *
  rw [val_append,ha,hb,expect_add_distrib]

theorem sub (ha : Matches u A h) (hb : Matches u B k) :
    Matches u (diff A B) (fun p => h p - k p) := by
  unfold Matches at *
  rw [val_diff,ha,hb,expect_sub_distrib]

theorem three (ha : Matches u A h) :
    Matches u (mul 3 A) (fun p => 3 * h p) := by
  unfold Matches at *
  rw [val_mul,ha,← mul_expect]; norm_num

theorem two (ha : Matches u A h) :
    Matches u (mul 2 A) (fun p => 2 * h p) := by
  unfold Matches at *
  rw [val_mul,ha,← mul_expect]; norm_num

theorem one (hu : mass u = 1) (a b : Addr) :
    Matches u (s a b) (fun p => oneD u (view p a) (view p b)) := val_s hu a b

theorem pair (hn : 12 < side n) (hu : mass u = 1) (a b c d : Addr) :
    Matches u (Lin.f a b c d)
      (fun p => twoD u (view p a) (view p b) (view p c) (view p d)) := val_f hn hu a b c d

end Matches

end Bilayer.Dynamic.Fourth
