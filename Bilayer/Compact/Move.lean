module

public import Bilayer.Compact.Nets

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Rearrangement under the sum of all placements -/

abbrev key (p : ℕ × ℕ) := p.1 * 4096 + p.2

def orient (p : ℕ × ℕ) := if Nat.ble p.1 p.2 then p else p.swap

def put (p : ℕ × ℕ) : Pairs → Pairs
  | [] => [p]
  | q :: v => if Nat.ble (key p) (key q) then p :: q :: v else q :: put p v

def normPairs : Pairs → Pairs
  | [] => []
  | p :: w => put (orient p) (normPairs w)

def localVal (n : ℕ) (z : ℝ) (w : Pairs) := localNet n z (decode w)
def globalVal (n : ℕ) (z : ℝ) (w : Pairs) := summed n z (decode w)

theorem val_cons (n : ℕ) (z : ℝ) (p : ℕ × ℕ) (w : Pairs) :
    localVal n z (p::w) = cord z (wrap n (pt p.1)) (wrap n (pt p.2)) * localVal n z w := rfl

theorem val_append (n : ℕ) (z : ℝ) (w v : Pairs) :
    localVal n z (w++v) = localVal n z w * localVal n z v := by
  rw [localVal,decode_append,localNet,weave_append]
  rfl

theorem val_put (n : ℕ) (z : ℝ) (p : ℕ × ℕ) (w : Pairs) :
    localVal n z (put p w) = localVal n z (p::w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [put]
    split
    · rfl
    rw [val_cons,ih,val_cons,val_cons,val_cons,mul_left_comm]

theorem val_normPairs (n : ℕ) (z : ℝ) (w : Pairs) :
    localVal n z (normPairs w) = localVal n z w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [normPairs,val_put,val_cons,val_cons,ih,orient]
    split
    · rfl
    rw [Prod.fst_swap,Prod.snd_swap,cord_swap]

def rotate (w : Pairs) := if valid w then change turn w else w

def offset (c : Chart) (b : ℕ) (w : Pairs) :=
  if (sites w).all (movable origin b) then change (move c origin b) w else w

def setOrigin (c : Chart) (h : ℕ) (w : Pairs) :=
  normPairs (offset c (h/2) (if Nat.beq (h%2) 0 then w else rotate w))

theorem rotate_eq (n : ℕ) (hz : 0 < z) (w : Pairs) :
    globalVal n z (rotate w) = globalVal n z w := by
  unfold rotate globalVal
  split
  next h => rw [decode_turn h,summed_swap hz]
  rfl

theorem offset_eq (hc : c.Fits n) (hs : limited c) (hz : 0 < z) (b : ℕ) (w : Pairs) :
    globalVal n z (offset c b w) = globalVal n z w := by
  unfold offset globalVal
  split
  next h =>
    rw [decode_move hs h,summed,small_local hc]
    exact summed_shift hz n _ _
  rfl

theorem setOrigin_eq (hc : c.Fits n) (hs : limited c) (hz : 0 < z) (h : ℕ) (w : Pairs) :
    globalVal n z (setOrigin c h w) = globalVal n z w := by
  have eq (u : Pairs) : globalVal n z (normPairs u) = globalVal n z u :=
    congrArg (copies n) (val_normPairs n z u)
  rw [setOrigin,eq,offset_eq hc hs hz]
  split
  · rfl
  exact rotate_eq n hz w

end Bilayer.Triplet.Cluster.Diagram.Compact
