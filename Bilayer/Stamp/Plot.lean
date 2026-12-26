module

public import Bilayer.Stamp.Dot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

/-! # Address zero is reserved for the extra site -/

def route (n : ℕ) : ℕ → Option (Rung n)
  | 0 => none
  | k+1 => some (wrap n (pt k))

def plot (n : ℕ) : Cell → Option (Rung n) :=
  Function.extend pt (route n) (fun _ => none)

@[simp] theorem plot_zero (n : ℕ) : plot n (pt 0) = none := by
  rw [plot,pt_inj.extend_apply]; rfl

@[simp] theorem plot_succ (n k : ℕ) : plot n (pt (k+1)) = some (wrap n (pt k)) := by
  rw [plot,pt_inj.extend_apply]; rfl

def relist (f : ℕ → ℕ) (T : Rows) := T.map (fun e => (e.1,change f e.2))

def rename (f : ℕ → ℕ) (a : Item) : Item := ⟨a.deg,relist f a.rows,a.price⟩

def inject (V : Plan) : Plan := V.map (rename Nat.succ)

theorem net_up (n : ℕ) (z : ℝ) (w : Pairs) :
    net (plot n) z (change Nat.succ w) = Marker.lift (localVal n z w) := by
  induction w with
  | nil => exact (lift_one).symm
  | cons p w ih =>
    rw [change,List.map_cons,← change,net_cons,ih,val_cons,lift_mul,lift_cord]
    simp

theorem amount_up (n : ℕ) (z : ℝ) (T : Rows) :
    amountAt (plot n) z (relist Nat.succ T) = Marker.lift (value n z T) := by
  induction T with
  | nil => exact (map_zero Marker.lift).symm
  | cons e T ih =>
    rw [relist,List.map_cons,← relist,amountAt_cons,value_cons,map_add,map_smul,ih]
    simp only [net_up]

theorem dot_up (n : ℕ) (z t : ℝ) (a : Item) :
    dot (plot n) z t (rename Nat.succ a) = Marker.lift (a.eval n z t) := by
  simp only [dot,rename,Item.eval,map_smul,amount_up]

theorem read_up (n : ℕ) (z t : ℝ) (V : Plan) :
    readAt (plot n) z t (inject V) = Marker.lift (interpret n z t V) := by
  induction V with
  | nil => exact (map_zero Marker.lift).symm
  | cons a V ih =>
    rw [inject,List.map_cons,← inject,readAt_cons,calc_cons',map_add,ih,dot_up]

theorem up_valid (h : Paid s n z t V) : ValidAt s (plot n) z t (inject V) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [dot_up,total_lift]
  exact h b hb
end Bilayer.Triplet.Cluster.Stamp
