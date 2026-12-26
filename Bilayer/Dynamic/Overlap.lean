module

public import Bilayer.Dynamic.Shape

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Shared endpoints of two scalar bonds -/

variable {u : Wave (box n g)} {i j k l : Addr}

theorem S_same (hu : mass u = 1) (i : Addr) : S u i i = 3 := by
  unfold S
  exact (expect_congr rfl fun p _ =>
    (oneD_self u (view p i)).trans (show 3 * mass u = 3 by rw [hu,mul_one])).trans
      (expect_const univ_nonempty _)

theorem S_comm (u : Wave (box n g)) (i j : Addr) : S u i j = S u j i :=
  expect_congr rfl fun _ _ => oneD_comm _ _ _

theorem F_comm (u : Wave (box n g)) (i j k l : Addr) : F u i j k l = F u k l i j :=
  expect_congr rfl fun _ _ => twoD_symm _ _ _ _ _

theorem first_pair (u : Wave P) (i j k l : Site P) : twoD u i j k l = twoD u j i k l := by
  rw [twoD,scalar_comm i j,twoD]

theorem F_left (u : Wave (box n g)) (i j k l : Addr) : F u i j k l = F u j i k l :=
  expect_congr rfl fun _ _ => first_pair _ _ _ _ _

theorem F_right (u : Wave (box n g)) (i j k l : Addr) : F u i j k l = F u i j l k := by
  rw [F_comm,F_left u k,F_comm]

theorem twoD_same (u : Wave P) (i k l : Site P) : twoD u i i k l = 3*oneD u k l := by
  rw [twoD,scalar_eq]
  simp only [LinearMap.add_apply,one_apply_eq_self,add_left,oneD,avg]
  ring

theorem F_same (u : Wave (box n g)) (i k l : Addr) : F u i i k l = 3*S u k l := by
  rw [S,mul_expect]
  exact expect_congr rfl fun _ _ => twoD_same _ _ _ _

theorem apart (hn : 12 < side n) (hi : Near i) (hj : Near j)
    (h : i ≠ j) (p : Pose n) : view p i ≠ view p j := mt (view_inj hn p hi hj).mp h

theorem F_self (hn : 12 < side n) (hu : mass u = 1)
    (hi : Near i) (hj : Near j) (h : i ≠ j) : F u i j i j = 3 - 2 * S u i j := by
  calc
    _ = 𝔼 p : Pose n, (3*mass u - 2 * oneD u (view p i) (view p j)) :=
      expect_congr rfl fun p _ => twoD_self (apart hn hi hj h p) u
    _ = _ := by rw [expect_sub_distrib,expect_const univ_nonempty,hu,mul_one,←mul_expect]; rfl

theorem F_share (hn : 12 < side n) (u : Wave (box n g))
    (hi : Near i) (hj : Near j) (hl : Near l)
    (h : i ≠ j) (f : i ≠ l) (e : j ≠ l) : F u i j i l = S u j l :=
  expect_congr rfl fun p _ =>
    twoD_share (apart hn hi hj h p) (apart hn hi hl f p) (apart hn hj hl e p) u

end Bilayer.Dynamic
