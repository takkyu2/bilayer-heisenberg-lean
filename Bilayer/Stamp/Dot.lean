module

public import Bilayer.Stamp.Net
public import Bilayer.Weighted.Compress

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {a b : Item}

theorem amountAt_append (α : Cell → R) (z : ℝ) (T U : Rows) :
    amountAt α z (T++U) = amountAt α z T + amountAt α z U := by simp [amountAt]

theorem amountAt_scale (α : Cell → R) (z : ℝ) (k : ℤ) (T : Rows) :
    amountAt α z (Compact.scale k T) = (k:ℂ) • amountAt α z T := by
  induction T with
  | nil => simp [Compact.scale,amountAt]
  | cons e T ih =>
    rw [Compact.scale,List.map_cons,← Compact.scale,amountAt_cons,amountAt_cons,ih]
    simp only [smul_add,smul_smul,Int.cast_mul]

theorem amountAt_tensor (α : Cell → R) (z : ℝ) (T U : Rows) :
    amountAt α z (Compact.tensor T U) = amountAt α z T * amountAt α z U := by
  induction T with
  | nil => simp [Compact.tensor,amountAt]
  | cons e T ih =>
    rw [Compact.tensor,List.flatMap_cons,← Compact.tensor,amountAt_append,ih,amountAt_cons,add_mul]
    congr 1
    clear ih
    induction U with
    | nil => simp [amountAt]
    | cons f U ih' =>
      rw [List.map_cons,amountAt_cons,amountAt_cons,mul_add]
      simp only [Int.cast_mul,net_append,smul_mul_assoc,mul_smul_comm,smul_smul] at ih' ⊢
      rw [ih',mul_comm (e.1:ℂ)]

def dot (α : Cell → R) (z t : ℝ) (a : Item) :=
  (t:ℂ)^a.deg • amountAt α z a.rows

def readAt (α : Cell → R) (z t : ℝ) (V : Plan) := (V.map (dot α z t)).sum

def ValidAt (s : Weighted.Units) (α : Cell → R) (z t : ℝ) (V : Plan) :=
  ∀ a ∈ V, total (dot α z t a) ≤ cash (a.price s)

theorem dot_times (α : Cell → R) (z t : ℝ) (a b : Item) :
    dot α z t (timesItem a b) = dot α z t a * dot α z t b := by
  simp only [dot,timesItem,amountAt_tensor,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm]

theorem readAt_append (α : Cell → R) (z t : ℝ) (V W : Plan) :
    readAt α z t (V ++ W) = readAt α z t V + readAt α z t W := by simp [readAt]

theorem readAt_cons (α : Cell → R) (z t : ℝ) (a : Item) (V : Plan) :
    readAt α z t (a::V) = dot α z t a + readAt α z t V := rfl

theorem readAt_empty (α : Cell → R) (z t : ℝ) : readAt α z t [] = 0 := rfl
end Bilayer.Triplet.Cluster.Stamp
