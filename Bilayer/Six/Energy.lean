module

public import Bilayer.Six.Contact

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

theorem fits_of_central {r : Arm} (h : central r) : fits r := by
  obtain ⟨ha,hb,hc⟩ := centers h
  simp only [fits,Bool.and_eq_true,Lin.near_eq]
  exact ⟨⟨ha.near (by decide),hb.near (by decide)⟩,hc.near (by decide)⟩

theorem network_congr (ha : Close 5 a) (hb : Close 5 b) (hc : Close 5 c)
    {U V : Addr → Addr → ℝ} (h : ∀ x y, Near x → Near y → U x y = V x y) :
    network g a b c U = network g a b c V := by
  unfold network
  congr 1
  · congr 1
    · exact fan_congr ha fun y hy => h a y (ha.near (by decide)) hy
    apply fan_congr hb
    intro y hy
    rw [h b y (hb.near (by decide)) hy]
  apply fan_congr hc
  intro y hy
  rw [h c y (hc.near (by decide)) hy]

theorem network_double (a b c : Addr) (K : Addr → Addr → ℝ) :
    network g a b c (fun x y => 2 * K x y) = 2 * network g a b c K := by
  have hz (p : Prop) [Decidable p] (q : ℝ) :
      (if p then 0 else 2*q) = 2 * (if p then 0 else q) := by split <;> simp
  simp only [network,fan,hz]
  ring

def exchangeRow (r s : Arm) := stencil s.c s.a s.b (switchRow r s)

theorem exchange_row_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {r s : Arm} (hr : fits r) (hs : central s) :
    val u (exchangeRow r s) = 2 * price u r s := by
  obtain ⟨ha,hb,hc⟩ := centers hs
  rw [exchangeRow,stencil_val,price,← network_double]
  exact network_congr hc ha hb fun x y hx hy =>
    switch_row_val hn hg hu hr (fits_of_central hs) hx hy

def energyRow (A B : List Arm) : Lin :=
  A.flatMap fun r => B.flatMap fun s => times r (times s (exchangeRow r s))

variable {A B : List Arm}

theorem energy_row_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) (hb : core B) : val u (energyRow A B) = 2 * total g (price u) A B := by
  have h (r : Arm) (hr : central r) :
      val u (B.flatMap fun s => times r (times s (exchangeRow r s))) =
        2 * (B.map fun s => r.weight g * (s.weight g * price u r s)).sum := by
    induction B with
    | nil => simp
    | cons s B ih =>
      simp only [core,List.all_cons,Bool.and_eq_true] at hb
      rw [List.flatMap_cons,val_append,val_times,val_times,ih hb.2,List.map_cons,List.sum_cons,
        exchange_row_val hn hg hu (fits_of_central hr) hb.1]
      ring
  induction A with
  | nil => simp [energyRow,total]
  | cons r A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    rw [energyRow,List.flatMap_cons,val_append,h r ha.1,← energyRow,ih ha.2,
      total,total,List.map_cons,List.sum_cons,mul_add]

theorem energy_nonneg (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) : 0 ≤ val u (energyRow A A) := by
  rw [energy_row_val hn hg hu ha ha]
  exact mul_nonneg (by norm_num) (energy_pos hn hg hu ha)

theorem energy_stationary (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) (hb : core B) :
    val u (Lin.diff (energyRow A B) (energyRow B A)) = 0 := by
  rw [val_diff,energy_row_val hn hg hu ha hb,energy_row_val hn hg hu hb ha,
    stationary hn hg hu ha hb,sub_self]

def row5 (a : Addr) := energyRow (treeAt (join (tilt a) a)) (treeAt (tilt a))

theorem row5_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) : val u (row5 a) = 6912 * around u 5 a := by
  rw [row5,energy_row_val hn hg hu (core_tree (tilting hx).2) (core_tree (tilting hx).1),
    around_five_at hn hg hu hx]
  ring

end Bilayer.Dynamic.Six
