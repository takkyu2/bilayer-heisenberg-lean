module

public import Bilayer.Reduction.Stamp
public import XXZ.TraceQuery

/-! TraceQuery on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {D : Dots.Index} {l : List Bands.Spins.Term} {u v : ℕ}

theorem Covers.query_ok (h : Covers D l) (n i j : ℕ) :
    Comes D (Bands.Spins.query n i j l) (label n (i,j)) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ he => Bool.noConfusion he
  | cons a l ih =>
    simp only [Bands.Spins.query,cond_eq_ite,Bool.and_eq_true,Nat.beq_eq]
    split
    · rename_i he
      rw [← he.1.1,← he.1.2,← he.2]
      exact h a List.mem_cons_self
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem label_sym (w : World) (n : ℕ) (z : Cell) :
    label n (rep z) w = label n z w := by
  have he : rep (rep z) = rep z := by
    have h1 : 0 ≤ max |z.1| |z.2| := (abs_nonneg _).trans (le_max_left _ _)
    have h2 : 0 ≤ min |z.1| |z.2| := le_min (abs_nonneg _) (abs_nonneg _)
    have h3 : min |z.1| |z.2| ≤ max |z.1| |z.2| := min_le_max
    simp only [rep,abs_of_nonneg h1,abs_of_nonneg h2,max_eq_left h3,min_eq_right h3]
  rw [label,label,he]

theorem Covers.buy (h : Covers D l) (n : ℕ) (z : Cell) (c : ℤ) :
    Comes D (Bands.Spins.purchase l n z c) (fun w => (c:ℝ) * label n z w) := by
  simp only [Bands.Spins.purchase,cond_eq_ite,beq_iff_eq]
  split
  · rename_i he
    simp only [he,Int.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => Dots.means_blank
  filter_upwards [(h.query_ok n (max z.1.natAbs z.2.natAbs)
    (min z.1.natAbs z.2.natAbs)).mul c] with w hw
  rw [← label_sym w n z,rep]
  simpa only [Nat.cast_max,Nat.cast_min,Int.natCast_natAbs] using hw

theorem collect_ok {α : Type} (s : List α) {r : α → Dots.Report} {f : World → α → ℝ}
    (hr : ∀ a ∈ s, Comes D (r a) (fun w => f w a)) :
    Comes D (Bands.Spins.collect r s) (fun w => Dots.total s (f w)) := by
  induction s with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a s ih =>
    exact (hr a List.mem_cons_self).add (ih fun b hb => hr b (List.mem_cons_of_mem _ hb))

end Sheet
end XY.Square.Layers
