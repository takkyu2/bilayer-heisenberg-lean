module

public import Bilayer.Six.Upper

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

/-! Merge identical terms of the second commutator. A power of the rung
coupling is part of the key. The coefficient can have either sign. -/

def orderArm (r : Arm) : Arm :=
  if addrCode r.b < addrCode r.a then {r with a := r.b, b := r.a} else r

def adjoinArm (r : Arm) : List Arm → List Arm
  | [] => [r]
  | s::B =>
    if r.a = s.a ∧ r.b = s.b ∧ r.c = s.c ∧ r.height = s.height then
      {s with coeff := r.coeff + s.coeff} :: B
    else s :: adjoinArm r B

def gatherArms (A : List Arm) := A.foldr (fun r => adjoinArm (orderArm r)) []

theorem adjoin_bundle (u : Wave (box n g)) (p : Pose n) (r : Arm) (A : List Arm) :
    bundle u p (adjoinArm r A) = (r.weight g : ℂ) • r.spin u p + bundle u p A := by
  induction A with
  | nil => rw [adjoinArm,bundle_cons]
  | cons s A ih =>
    rw [adjoinArm]
    split
    · rename_i h
      simp only [bundle_cons,Arm.weight,Arm.spin,h.1,h.2.1,h.2.2.1,h.2.2.2,
        Int.cast_add,add_mul,Complex.ofReal_add,add_smul,add_assoc]
    rw [bundle_cons,bundle_cons,ih,add_left_comm]

theorem gather_bundle (u : Wave (box n g)) (p : Pose n) (A : List Arm) :
    bundle u p (gatherArms A) = bundle u p A := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    change bundle u p (adjoinArm (orderArm r) (gatherArms A)) = _
    rw [adjoin_bundle,ih,bundle_cons,orderArm]
    split
    · simp only [Arm.spin,Arm.weight,scalar_comm (P:=box n g) (view p r.b) (view p r.a)]
    rfl

theorem adjoin_core {r : Arm} (hr : central r) {A : List Arm} (ha : core A) :
    core (adjoinArm r A) := by
  induction A with
  | nil => simp [core,adjoinArm,hr]
  | cons s A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    rw [adjoinArm]
    split
    · simpa [core,central] using And.intro ha.1 ha.2
    simpa only [core,List.all_cons,Bool.and_eq_true] using And.intro ha.1 (ih ha.2)

theorem gather_core {A : List Arm} (ha : core A) : core (gatherArms A) := by
  induction A with
  | nil => exact ha
  | cons r A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    apply adjoin_core _ (ih ha.2)
    rw [orderArm]
    split
    · simp only [central,Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1.1.symm,ha.1.2⟩
    exact ha.1

theorem gather_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {A B : List Arm} (ha : core A) (hb : core B) :
    val u (sparseEnergy (gatherArms A) (gatherArms B)) = val u (sparseEnergy A B) := by
  rw [sparse_val hn hg hu (gather_core ha) (gather_core hb),sparse_val hn hg hu ha hb,
      energy_total hn hg hu _ (gather_core hb),energy_total hn hg hu _ hb]
  simp only [cost,gather_bundle]

end Bilayer.Dynamic.Six
