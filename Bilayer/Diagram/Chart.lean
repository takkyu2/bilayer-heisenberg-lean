module

public import Bilayer.Diagram.Root

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # The small tori and the unrestricted diagram chart

The index m bounds only the distances that need to be compared to the
two ends of a fixed edge. Words outside this chart are not accepted as
inputs to the edge rule. The expansion and the resulting norm bounds
are independent of any injectivity between other vertices. -/

structure Chart where
  m : ℕ
  periodic : Bool

def Chart.Fits (c : Chart) (n : ℕ) : Prop :=
  c.m ≤ side n ∧ (c.periodic = true → c.m = side n)

def Chart.reduce (c : Chart) (a : Cell) : Cell :=
  if c.periodic then (a.1 % c.m, a.2 % c.m) else a

def east : Cell := (1,0)
def safe (c : Chart) (a : Cell) : Bool :=
  a.1.natAbs < c.m && (a.1-1).natAbs < c.m && a.2.natAbs < c.m

def ok (c : Chart) (w : Net) := (ends w).all (safe c)

def small (c : Chart) (w : Net) : Net :=
  if c.periodic then relabel c.reduce w else w

variable {n : ℕ} {z : ℝ} {a : Cell} {w v : Net} {c : Chart}

theorem wrap_reduce (hc : c.Fits n) (a : Cell) :
    wrap n (c.reduce a) = wrap n a := by
  rw [Chart.reduce]
  split
  next h =>
    rw [hc.2 h]
    simp [wrap,ZMod.intCast_mod]
  rfl

theorem small_local (hc : c.Fits n) (z : ℝ) (w : Net) :
    localNet n z (small c w) = localNet n z w := by
  unfold small localNet
  split
  · rw [weave_relabel]
    exact weave_eq _ fun a _ => wrap_reduce hc a
  rfl

theorem abs_bound (hc : c.Fits n) {a b : Cell} (h₁ : (a.1-b.1).natAbs < c.m)
    (h₂ : (a.2-b.2).natAbs < c.m) (he : wrap n a = wrap n b) : a = b := by
  have h : wrap n (a-b) = 0 := by rw [map_sub,he,sub_self]
  have cut {k : ℤ} (hk : k.natAbs < c.m) (hz : (k : Coord n) = 0) : k = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd k (side n)).mp hz)
      (by rw [Int.natAbs_natCast]; exact hk.trans_le hc.1)
  exact Prod.ext (sub_eq_zero.mp (cut h₁ (congrArg Prod.fst h)))
    (sub_eq_zero.mp (cut h₂ (congrArg Prod.snd h)))

theorem safe_zero (hc : c.Fits n) (ha : safe c a) : wrap n a = 0 ↔ a = 0 := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ⟨fun h => abs_bound hc (by simpa using ha.1.1) (by simpa using ha.2)
    (by rw [h,map_zero]), by rintro rfl; simp⟩

theorem safe_east (hc : c.Fits n) (ha : safe c a) : wrap n a = ex n ↔ a = east := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ⟨fun h => abs_bound hc ha.1.2 (by simpa [east] using ha.2) h,by rintro rfl; rfl⟩

theorem ok_iff : ok c w ↔ ∀ a ∈ ends w, safe c a := List.all_eq_true

theorem ok_append : ok c (w++v) ↔ ok c w ∧ ok c v := by
  simp [ok,ends]

theorem ok_cons {p : Leg} : ok c (p::w) ↔ safe c p.1 ∧ safe c p.2 ∧ ok c w := by
  simp [ok,ends]

theorem local_left (hc : c.Fits n) (hw : ok c w) (h : (0:Cell) ∉ ends w) (z : ℝ) :
    Clear 0 (localNet n z w) := by
  apply weave_clear
  intro a ha e
  exact h ((safe_zero hc (ok_iff.mp hw a ha) |>.mp e.symm) ▸ ha)

theorem local_right (hc : c.Fits n) (hw : ok c w) (h : east ∉ ends w) (z : ℝ) :
    Clear (ex n) (localNet n z w) := by
  apply weave_clear
  intro a ha e
  exact h ((safe_east hc (ok_iff.mp hw a ha) |>.mp e.symm) ▸ ha)

theorem east_ne (n : ℕ) : (0 : Rung n) ≠ ex n := by simpa [lattice] using site_ne (0 : Rung n) false

theorem shift_local (hc : c.Fits n) (hz : 0 < z) (hw : ok c w) :
    shift 0 (ex n) (localNet n z w) =
      localNet n z (relabel (Equiv.swap 0 east) w) := by
  rw [shift,localNet,localNet,pull_weave hz,weave_relabel]
  apply weave_eq
  intro a ha
  simp only [comp_apply]
  by_cases h : a = 0
  · rw [h,map_zero,Equiv.swap_apply_left,Equiv.swap_apply_left]; rfl
  by_cases h' : a = east
  · subst a
    rw [Equiv.swap_apply_right,map_zero]
    exact Equiv.swap_apply_right 0 (ex n)
  have h₁ := ok_iff.mp hw a ha
  rw [Equiv.swap_apply_of_ne_of_ne ((safe_zero hc h₁).not.mpr h)
    ((safe_east hc h₁).not.mpr h'),Equiv.swap_apply_of_ne_of_ne h h']

end Bilayer.Triplet.Cluster.Diagram
