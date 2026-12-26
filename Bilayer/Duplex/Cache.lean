module

public import Bilayer.Duplex.Receipt
public import XXZ.Atlas.First

/-! Retain the exact kernel-checked subtotals on the three densest pages. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Dots.Atlas.Singlet (Paid)
open Dots.Atlas (Pages)
open Dots (Verified)

def shifted {a k} (x : Paid a k) : Paid (liftPlane a) (199+k) :=
  ⟨x.amount,by
    rw [liftPlane,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact x.checked⟩

theorem first_cached {p z a : Pages} {r k} (x : Paid a k)
    (h : Dots.closed (startPage p z (fun _ => x.amount) r k)) :
    Verified (Dots.closed ∘ startPage p z a r) k 1 := by
  intro i hi hi'
  have : i = k := by omega
  subst i
  simp only [startPage,Dots.Atlas.join,Dots.Atlas.times,← x.checked] at h
  exact h

theorem last_cached {p q r s t u z a b : Pages} {d k} (x : Paid a k) (y : Paid b k)
    (h : Dots.closed (endPage p q r s t u z (fun _ => x.amount) (fun _ => y.amount) d k)) :
    Verified (Dots.closed ∘ endPage p q r s t u z a b d) k 1 := by
  intro i hi hi'
  have : i = k := by omega
  subst i
  simp only [endPage,Dots.Atlas.join,Dots.Atlas.times,← x.checked,← y.checked] at h
  exact h

end XY.Square.Layers.Both.Atlas
