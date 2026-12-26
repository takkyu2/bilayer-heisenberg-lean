module

public import Bilayer.Six.Swap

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

def pin (a : Addr) : Reduce.Pin :=
  if h : Lin.near a then ⟨a,Lin.near_eq.mp h⟩ else ⟨home,Lin.near_eq.mp (by decide)⟩

theorem pin_view (hn : 12 < side n) (g : ℝ) (p : Pose n) (ha : Near a) :
    Reduce.embed hn g p (pin a) = view p a := by
  rw [pin,dite_eq_left (Lin.near_eq.mpr ha)]
  rfl

def switchRow (r s : Arm) (x y : Addr) :=
  Reduce.exchange (pin r.c) (pin r.a) (pin r.b) (pin s.c) (pin s.a) (pin s.b)
    (pin x) (pin y)

theorem switch_row_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {r s : Arm} (hr : fits r) (hs : fits s) {x y : Addr} (hx : Near x) (hy : Near y) :
    val u (switchRow r s x y) = 2 * 𝔼 p, localSwitch u r s p x y := by
  obtain ⟨t,ht,ha⟩ := alignment hg hu
  obtain ⟨ha',hb,hc⟩ := sites hr
  obtain ⟨hd,he,hf⟩ := sites hs
  rw [switchRow,Reduce.exchange_val hn hu.1 ht ha]
  simp only [localSwitch,pin_view _ _ _ ha',pin_view _ _ _ hb,pin_view _ _ _ hc,
    pin_view _ _ _ hd,pin_view _ _ _ he,pin_view _ _ _ hf,pin_view _ _ _ hx,pin_view _ _ _ hy]

def fanRow (x : Addr) (H : Addr → Lin) :=
  Lin.shift (H (join x vertical)) ++ H (join x east) ++ H (join x north) ++
    H (join x west) ++ H (join x south)

theorem fan_val (u : Wave (box n g)) (x : Addr) (H : Addr → Lin) :
    val u (fanRow x H) = fan g x (fun y => val u (H y)) := by
  simp only [fanRow,fan,val_append,val_shift]

def stencil (a b c : Addr) (K : Addr → Addr → Lin) :=
  fanRow a (K a) ++
  fanRow b (fun y => if a=b ∨ a=y then [] else K b y) ++
  fanRow c (fun y => if (a=c ∨ a=y) ∨ (b=c ∨ b=y) then [] else K c y)

theorem stencil_val (u : Wave (box n g)) (a b c : Addr) (K : Addr → Addr → Lin) :
    val u (stencil a b c K) = network g a b c (fun x y => val u (K x y)) := by
  simp only [stencil,val_append,fan_val,network,apply_ite (val u),val_nil]


end Bilayer.Dynamic.Six
