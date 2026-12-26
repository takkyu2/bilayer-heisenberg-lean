module

public import Bilayer.Six.Network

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

def innerSite (x : Addr) : Bool := decide (|x.1.1| ≤ 5 ∧ |x.1.2| ≤ 5)

def central (r : Arm) := innerSite r.a && innerSite r.b && innerSite r.c

def core (B : List Arm) := B.all central

theorem centers {r : Arm} (hr : central r) :
    Close 5 r.a ∧ Close 5 r.b ∧ Close 5 r.c := by
  simpa [Close,Pauli.Patch.Inside,central,innerSite,and_assoc] using hr

def price (u : Wave (box n g)) (r s : Arm) :=
  network g s.c s.a s.b (fun x y => 𝔼 p, localSwitch u r s p x y)

def total (g : ℝ) (H : Arm → Arm → ℝ) (A B : List Arm) :=
  (A.map fun r => (B.map fun s => r.weight g * (s.weight g * H r s)).sum).sum

variable {A B : List Arm}

/-- All coefficients, including powers of the vertical coupling, are explicit. -/
theorem energy_total (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (A : List Arm) (hb : core B) :
    total g (price u) A B = 2 * 𝔼 p, cost u p A B := by
  have hrow (r : Arm) :
      (B.map fun s => r.weight g * (s.weight g * price u r s)).sum =
      𝔼 p, 6 * prodR ((r.weight g:ℂ) • r.spin u p) (L u (bundle u p B)) := by
    induction B with
    | nil => simp [bundle,L]
    | cons s B ih =>
      simp only [core,List.all_cons,Bool.and_eq_true] at hb
      obtain ⟨ha,hb',hc⟩ := centers hb.1
      rw [List.map_cons,List.sum_cons,ih hb.2,price,network_val hn hg hu r s ha hb' hc,
        mul_expect,mul_expect]
      simp only [bundle_cons,L_add,add_right,mul_add,expect_add_distrib]
      congr 1
      refine expect_congr rfl fun p _ => ?_
      rw [L_scale,scale_left,prodR_scale]; ring
  rw [mul_expect]
  suffices total g (price u) A B = 𝔼 p, 6 * prodR (bundle u p A) (L u (bundle u p B)) by
    rw [this]
    refine expect_congr rfl fun p _ => ?_
    unfold cost
    ring
  induction A with
  | nil => simp [total,bundle,prodR_comm 0]
  | cons r A ih =>
    rw [total,List.map_cons,List.sum_cons,hrow,← total,ih]
    simp only [bundle_cons,add_left,mul_add,expect_add_distrib]

theorem stationary (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) (hb : core B) : total g (price u) A B = total g (price u) B A := by
  rw [energy_total hn hg hu A hb,energy_total hn hg hu B ha]
  exact congrArg (2 * ·) (expect_congr rfl fun p _ => cost_symm u p _ _)

theorem energy_pos (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) : 0 ≤ total g (price u) A A := by
  rw [energy_total hn hg hu A ha]
  exact mul_nonneg (by norm_num) (expect_nonneg fun p _ => cost_nonneg hu _ _)

end Bilayer.Dynamic.Six
