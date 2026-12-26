module

public import Bilayer.Triad.Joined

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

inductive Feature where
  | one : Addr → Feature
  | two : Addr → Addr → Feature
  | three : Addr → Addr → Addr → Feature
deriving DecidableEq

open Lin

def valid : Feature → Prop
  | .one i => Near i
  | .two i j => Near i ∧ Near j ∧ i ≠ j
  | .three i a b => Good i a b

def ready : Feature → Bool
  | .one i => near i
  | .two i j => near i && near j && i != j
  | .three i a b =>
    near i && near a && near b && i != a && i != b && a != b &&
    (i == home || a == home || b == home)

theorem ready_iff (v : Feature) : ready v = true ↔ valid v := by
  cases v <;> simp [ready,valid,Good,near_eq,and_assoc,or_assoc]

def eval (u : Wave (box n g)) : Feature → Family n g
  | .one i => atom u i
  | .two i j => edge u i j
  | .three i a b => spin u i a b

def entry : Feature → Feature → Lin
  | .one i, .one j => s i j
  | .one i, .two j k | .two j k, .one i => flip j k i
  | .one i, .three j a b | .three j a b, .one i => f i j a b
  | .two i j, .two k l => zpair i j k l
  | .two i j, .three k a b | .three k a b, .two i j => zmixed i j k a b
  | .three i a b, .three j c d => joined i a b j c d

variable {u : Wave (box n g)}

theorem entry_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {v w : Feature} (hv : valid v) (hw : valid w) :
    val u (entry v w) = form (eval u v) (eval u w) := by
  cases v <;> cases w <;> simp only [eval,entry,valid] at *
  · rw [val_s hu.1,atom_atom hg hu]
  · exact (flip_val hn hg hu hw.1 hw.2.1 hv hw.2.2).trans (swap ..)
  · rw [val_f hn hu.1,atom_spin hg hu]
  · exact flip_val hn hg hu hv.1 hv.2.1 hw hv.2.2
  · rw [val_zpair hn hu.1,edge_edge hn hg hu hv.1 hv.2.1 hw.1 hw.2.1 hv.2.2 hw.2.2]
  · obtain ⟨a,b,c,d,e,f,_⟩ := hw
    rw [val_zmixed hn hu.1,edge_spin hn hg hu hv.1 hv.2.1 a b c hv.2.2 f d e]
  · rw [val_f hn hu.1,swap,atom_spin hg hu]
  · obtain ⟨a,b,c,d,e,f,_⟩ := hv
    rw [val_zmixed hn hu.1,swap,edge_spin hn hg hu hw.1 hw.2.1 a b c hw.2.2 f d e]
  exact joined_val hn hg hu hv hw

end Bilayer.Dynamic.Triad
