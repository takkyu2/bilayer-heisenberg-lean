module

public import Bilayer.Reach.Far

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

theorem forms_zero {A : Type} [DecidableEq A] {i j k l r : A}
    (D : A → A → ℝ) (F : A → A → A → A → ℝ)
    (a : i ≠ k) (b : i ≠ l) (c : i ≠ r) (d : j ≠ k) (e : j ≠ l) (f : j ≠ r) :
    outForm D F i j k l r = 0 ∧ inForm D F i j k l r = 0 := by
  simp [inForm,outForm,pathForm,Dynamic.mixed,checkEdge,signAt,
    a,b,c,d,e,f,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

theorem third_zero (hn : 26 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {i : Addr} (hi : Close 12 i) (hf : ¬Close 3 i) :
    around u 3 i = 0 := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have he (p : Pose n) : 96 * data u (view p i) p.2 3 =
      fan g i (fun j => fan g home (fun l =>
        fan g l (fun m => outForm (oneD u) (twoD u)
          (view p i) (view p j) (view p home) (view p l) (view p m)) -
        fan g home (fun m => inForm (oneD u) (twoD u)
          (view p i) (view p j) (view p home) (view p l) (view p m)))) := by
    rw [← view_home p]
    refine (measure_three hu hz hv (view p i) (view p home)).trans ?_
    simp only [from_view (show 12 < side n by omega) hg]
  suffices h : ∀ p : Pose n, data u (view p i) p.2 3 = 0 by simp [around,h]
  intro p
  have hi' {y} (hy : Close 2 y) := separated hn p (x:=i)
    (by simp only [Close,Pauli.Patch.Inside] at *; omega)
    (by simp only [Close,Pauli.Patch.Inside] at *; omega) hy
  refine (mul_eq_zero.mp ((he p).trans ?_)).resolve_left (by norm_num)
  apply fan_far g hi hf
  intro j hj hj'
  have hj'' {y} (hy : Close 2 y) := separated hn p hj hj' hy
  apply fan_zero (close_home 0)
  intro l hl
  have hl' : Close 2 l := by simp only [Close,Pauli.Patch.Inside] at hl ⊢; omega
  have hh := close_home 2
  rw [fan_zero hl,fan_zero (close_home 0),sub_zero]
  · intro r hr
    have hr' : Close 2 r := by simp only [Close,Pauli.Patch.Inside] at hr ⊢; omega
    exact (forms_zero (A:=Site (box n g)) (oneD u) (twoD u) (hi' hh) (hi' hl') (hi' hr') (hj'' hh) (hj'' hl') (hj'' hr')).2
  · intro r hr
    exact (forms_zero (A:=Site (box n g)) (oneD u) (twoD u) (hi' hh) (hi' hl') (hi' hr) (hj'' hh) (hj'' hl') (hj'' hr)).1

end Bilayer.Reach
