module

public import Bilayer.Six.Gather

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

/-! The second commutator at a reference site is invariant under a
change of frame fixing that site. Only the other factor needs to be
moved. The frame may be chosen separately for each summand. -/

def turnArm (f : Frame) (r : Arm) : Arm :=
  {r with a := orient f r.a, b := orient f r.b, c := orient f r.c}

def armIndex (r : Arm) :=
  let i := addrCode r.a
  let j := addrCode r.b
  Nat.pair (addrCode r.c) (Nat.pair (min i j) (max i j))

def frames : List Frame :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def bestArm (x : Addr) (r : Arm) : List Frame → Arm
  | [] => r
  | f::fs =>
    let t := bestArm x r fs
    if orient f x = x ∧ armIndex (turnArm f r) < armIndex t then turnArm f r else t

theorem bestArm_spec (x : Addr) (r : Arm) (fs : List Frame) :
    ∃ f, orient f x = x ∧ bestArm x r fs = turnArm f r := by
  induction fs with
  | nil => exact ⟨(false,false,false),rfl,rfl⟩
  | cons f fs ih =>
    rw [bestArm]
    split
    · rename_i h
      exact ⟨f,h.1,rfl⟩
    exact ih

theorem turn_central {r : Arm} (h : central r) (f : Frame) : central (turnArm f r) := by
  have h' (a : Addr) (ha : innerSite a) : innerSite (orient f a) := by
    rcases f with ⟨_|_,_|_,_|_⟩ <;> simp [innerSite,orient,turnCell] at ha ⊢ <;> tauto
  simp only [central,turnArm,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h' _ h.1.1,h' _ h.1.2⟩,h' _ h.2⟩

def chooseArms (x : Addr) (A : List Arm) := A.map fun r => bestArm x r frames

theorem choose_core (x : Addr) {A : List Arm} (h : core A) : core (chooseArms x A) := by
  rw [core,List.all_eq_true] at h
  rw [core,chooseArms,List.all_map,List.all_eq_true]
  intro r hr
  obtain ⟨f,_,hf⟩ := bestArm_spec x r frames
  simp only [Function.comp_apply,hf]
  exact turn_central (h r hr) f

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem turn_cost (x : Addr) (r : Arm) (f : Frame) (hf : orient f x = x) :
    (𝔼 p, cost u p [turnArm f r] (treeAt x)) =
      𝔼 p, cost u p [r] (treeAt x) := by
  refine Fintype.expect_equiv (reorient f) _ _ fun p => ?_
  have h : view (reorient f p) x = view p x := (view_orient p f x).symm.trans (by rw [hf])
  simp only [cost,treeAt_eq hn hg hu,h]
  simp only [bundle,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,Arm.weight,Arm.spin,turnArm,view_orient]

theorem choose_val {x : Addr} (hx : Close 3 x) {A : List Arm} (ha : core A) :
    val u (sparseEnergy (chooseArms x A) (treeAt x)) =
      val u (sparseEnergy A (treeAt x)) := by
  have hb := core_tree hx
  induction A with
  | nil => rfl
  | cons r A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    obtain ⟨f,hf,hbest⟩ := bestArm_spec x r frames
    have hr : core [r] := by simp [core,ha.1]
    have ht : core [turnArm f r] := by simp [core,turn_central ha.1]
    change val u (sparseEnergy ([bestArm x r frames] ++ chooseArms x A) (treeAt x)) =
      val u (sparseEnergy ([r] ++ A) (treeAt x))
    rw [sparse_append_left,sparse_append_left,val_append,val_append,ih ha.2,hbest,
      sparse_val hn hg hu ht hb,sparse_val hn hg hu hr hb,
      energy_total hn hg hu _ hb,energy_total hn hg hu _ hb,turn_cost hn hg hu x r f hf]

def leftArms (a : Addr) := gatherArms (chooseArms (tilt a) (treeAt (join (tilt a) a)))
def rightArms (a : Addr) := gatherArms (treeAt (tilt a))
def orbit5 (a : Addr) := sparseEnergy (leftArms a) (rightArms a)

theorem orbit5_val (hx : Close 6 a) : val u (orbit5 a) = 6912 * around u 5 a := by
  obtain ⟨h₁,h₂⟩ := tilting hx
  rw [orbit5,leftArms,rightArms,
    gather_val hn hg hu (choose_core _ (core_tree h₂)) (core_tree h₁),
    choose_val hn hg hu h₁ (core_tree h₂)]
  exact sparse5_val hn hg hu hx

end Bilayer.Dynamic.Six
