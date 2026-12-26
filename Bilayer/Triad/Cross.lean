module

public import Bilayer.Triad.Meet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open Lin

variable {u : Wave (box n g)} {i j a b c d : Addr}

def flip (i j r : Addr) : Lin := mul (zsign i j r) (s i j)
def bothEnds (j b i d : Addr) : Lin :=
  diff (s b d) (flip i d b ++ flip j b d) ++ zpair j b i d

def firstEnd (j b i c d : Addr) : Lin :=
  if i=c then bothEnds j b i d else if i=d then bothEnds j b i c
  else diff (f b i c d) (zmixed j b i c d)

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu

theorem flip_val (hi : Near i) (hj : Near j) (ha : Near a) (h : i ≠ j) :
    Lin.val u (flip i j a) = form (edge u i j) (atom u a) := by
  rw [flip,val_mul,val_zsign,val_s hu.1,edge_atom hn hg hu hi hj ha h]

theorem bothEnds_val (hj : Near j) (hb : Near b) (hi : Near i) (hd : Near d)
    (h : j ≠ b) (e : i ≠ d) :
    Lin.val u (bothEnds j b i d) = form (spin u j j b) (spin u i i d) := by
  rw [bothEnds,val_append,val_diff,val_s hu.1,val_append,
    flip_val hn hg hu hi hd hb e,flip_val hn hg hu hj hb hd h,val_zpair hn hu.1,
    repeated_site hn hj hb h,repeated_site hn hi hd e,minus,
    swap (atom u b),minus,swap (edge u j b) (_ - _),minus,swap (edge u i d) (edge u j b),
    swap (atom u d) (edge u j b),atom_atom hg hu,S_comm u d b,
    edge_edge hn hg hu hj hb hi hd h e]
  ring

theorem firstEnd_val (hj : Near j) (hb : Near b) (hi : Near i) (hc : Near c) (hd : Near d)
    (h : j ≠ b) (e : c ≠ d) :
    Lin.val u (firstEnd j b i c d) = form (spin u j j b) (spin u i c d) := by
  rw [firstEnd]
  split
  next q => subst c; exact bothEnds_val hn hg hu hj hb hi hd h e
  next q =>
    split
    next r =>
      subst d
      rw [spin_commute u i c i]
      exact bothEnds_val hn hg hu hj hb hi hc h e.symm
    next r =>
      rw [val_diff,val_f hn hu.1,val_zmixed hn hu.1,
        repeated_site hn hj hb h,minus,atom_spin hg hu, edge_spin hn hg hu hj hb hi hc hd h e q r]

end Bilayer.Dynamic.Triad
