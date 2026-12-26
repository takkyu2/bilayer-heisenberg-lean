module

public import Bilayer.Dynamic.Projection

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Local forms of the spatial averages -/

variable {u : Wave (box n g)} {i : Addr}

def two (g : ℝ) (D : Addr → Addr → ℝ) (F : Addr → Addr → Addr → Addr → ℝ) (x : Addr) :=
  fan g x (fun j => fan g home (fun l => pairForm D F x j home l))

def three (g : ℝ) (D : Addr → Addr → ℝ) (F : Addr → Addr → Addr → Addr → ℝ) (x : Addr) :=
  fan g x (fun j => fan g home (fun l =>
    fan g l (outForm D F x j home l) - fan g home (inForm D F x j home l)))

theorem mean_zero (hg : 0 ≤ g) (hu : Ground (box n g) u) (i : Addr) :
    12 * around u 0 i = S u i home := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  simp only [around,S,view_home,mul_expect]
  refine expect_congr rfl fun p _ => ?_
  exact (congrArg (12 * ·) (data_zero u (view p i) p.2)).trans (oneD_eq hz hv _ _).symm

theorem mean_two (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hi : Close 4 i) : 48 * around u 2 i = two g (S u) (F u) i := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have he (p : Pose n) : 48 * data u (view p i) p.2 2 =
      fan g i (fun j => fan g home (fun l =>
        pairForm (oneD u) (twoD u) (view p i) (view p j) (view p home) (view p l))) := by
    rw [← view_home p]
    refine (measure_two hu hz hv (view p i) (view p home)).trans ?_
    simp only [from_view hn hg]
  simp only [around,mul_expect,he,expect_fan,two]
  exact fan_congr hi fun j hj => fan_congr (close_home 0) fun l hl =>
    mean_pair hn u (hi.near (by decide)) (hj.near (by decide))
      ((close_home 0).near (by decide)) (hl.near (by decide))

theorem mean_three (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hi : Close 4 i) : 96 * around u 3 i = three g (S u) (F u) i := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have he (p : Pose n) : 96 * data u (view p i) p.2 3 =
      fan g i (fun j => fan g home (fun l =>
        fan g l (fun m => outForm (oneD u) (twoD u)
          (view p i) (view p j) (view p home) (view p l) (view p m)) -
        fan g home (fun m => inForm (oneD u) (twoD u)
          (view p i) (view p j) (view p home) (view p l) (view p m)))) := by
    rw [← view_home p]
    refine (measure_three hu hz hv (view p i) (view p home)).trans ?_
    simp only [from_view hn hg]
  simp only [around,mul_expect,he,expect_fan,expect_sub_distrib,three]
  refine fan_congr hi fun j hj => fan_congr (close_home 0) fun l hl => congrArg₂ (·-·) ?_ ?_
  · exact fan_congr hl fun m hm => mean_out hn u (hi.near (by decide)) (hj.near (by decide))
      ((close_home 0).near (by decide)) (hl.near (by decide)) (hm.near (by decide))
  · exact fan_congr (close_home 0) fun m hm =>
      mean_in hn u (hi.near (by decide)) (hj.near (by decide))
        ((close_home 0).near (by decide)) (hl.near (by decide)) (hm.near (by decide))

theorem around_orient (u : Wave (box n g)) (k : ℕ) (f : Frame) (x : Addr) :
    around u k (orient f x) = around u k x := by
  exact Fintype.expect_equiv (reorient f) _ _ fun p => by rw [view_orient]; rfl

end Bilayer.Dynamic
