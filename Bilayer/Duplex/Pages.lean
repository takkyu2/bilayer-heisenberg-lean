module

public import Bilayer.Duplex.Area
public import XXZ.AtlasPages

/-! Pages for operators on both layers, adapted from Bilayer.Reduction.Pages. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}
  {F : Dots.Atlas.Family} {p q : Dots.Atlas.Region} {x y : World → ℝ}

def Amount (D : Dots.Index) (n : ℕ) (p : Dots.Atlas.Pages) (w : World) (x : ℝ) :=
  ∃ f : ℕ → ℝ, (∀ k < n, Dots.Means (value (Dots.Atlas.page D k) w) (p k) (f k)) ∧
    ∑ k ∈ range n, f k = x

def Gives (D : Dots.Index) (n : ℕ) (p : Dots.Atlas.Pages) (x : World → ℝ) :=
  ∀ᶠ w in large, Amount D n p w (x w)

variable {a b : Dots.Atlas.Pages} {z u : ℝ}

theorem Amount.add (ha : Amount D n a w z) (hb : Amount D n b w u) :
    Amount D n (Dots.Atlas.join a b) w (z+u) := by
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨g,hg,rfl⟩ := hb
  exact ⟨fun i => f i+g i,fun i hi => (hf i hi).add (hg i hi),sum_add_distrib⟩

theorem Amount.mul (ha : Amount D n a w z) (c : ℤ) :
    Amount D n (Dots.Atlas.times c a) w ((c:ℝ)*z) := by
  obtain ⟨f,hf,rfl⟩ := ha
  exact ⟨fun i => (c:ℝ)*f i,fun i hi => (hf i hi).mul c,(mul_sum ..).symm⟩

theorem Amount.done (ha : Amount D n a w z) (h : Dots.Verified (Dots.closed ∘ a) 0 n) : z = 0 := by
  obtain ⟨f,hf,rfl⟩ := ha
  refine sum_eq_zero fun i hi => (hf i (mem_range.mp hi)).done ?_
  exact h i (Nat.zero_le _) (by simpa using mem_range.mp hi)

theorem zero_gives (D n) : Gives D n Dots.Atlas.empty (fun _ => 0) :=
  Eventually.of_forall fun _ => ⟨fun _ => 0,fun _ _ => Dots.means_blank,by simp⟩

theorem Gives.add (ha : Gives D n a x) (hb : Gives D n b y) :
    Gives D n (Dots.Atlas.join a b) (fun w => x w + y w) := by
  filter_upwards [ha,hb] with w h h' using h.add h'

theorem Gives.mul (ha : Gives D n a x) (c : ℤ) :
    Gives D n (Dots.Atlas.times c a) (fun w => (c:ℝ)*x w) :=
  ha.mono fun _ h => h.mul c

def subtotal (D : Dots.Index) (s : Dots.Atlas.Slice) (w : World) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 =>
    let i := Nat.add (s.offset k) j
    (s.terms i:ℝ) * value (Dots.Atlas.page D k) w (Nat.land (s.labels i) 511) + subtotal D s w k j

theorem localLine_ok (D s E w k j) :
    Dots.Means (value (Dots.Atlas.rowIndex D s E) w) (Dots.Atlas.localLine D s E k j) (subtotal D s w k j) := by
  induction j with
  | zero => exact Dots.means_blank
  | succ j ih =>
    apply Dots.Means.add _ ih
    apply Dots.Means.test
    intro h
    have he := Dots.Atlas.above_ok h
    let i := Nat.add (s.offset k) j
    have hh := Dots.means_mono (q:=value (Dots.Atlas.rowIndex D s E) w) i (s.terms i)
    simp only [value,i,he] at hh
    exact hh

theorem wideLine_ok (D s w k j) :
    Dots.Means (value (Dots.Atlas.page D k) w) (Dots.Atlas.wideLine s k j) (subtotal D s w k j) := by
  induction j with
  | zero => exact Dots.means_blank
  | succ j ih => exact (Dots.means_mono _ _).add ih

theorem gathered_ok (D s E w n) :
    Dots.Means (value (Dots.Atlas.rowIndex D s E) w) (Dots.Atlas.gathered D s E n)
      (∑ k ∈ range n, subtotal D s w k (Dots.Atlas.span s k)) := by
  induction n with
  | zero => rw [sum_range_zero]; exact Dots.means_blank
  | succ k ih =>
    rw [sum_range_succ,add_comm (∑ i ∈ range k, subtotal D s w i (Dots.Atlas.span s i))]
    exact (localLine_ok D s E w k (Dots.Atlas.span s k)).add ih

theorem relocate {s E r} (h : Comes (Dots.Atlas.rowIndex D s E) r x) (he : Dots.Atlas.agrees D n s E r) :
    Gives D n (Dots.Atlas.spread s) x := by
  filter_upwards [h] with w hw
  have hz := (hw.add ((gathered_ok D s E w n).mul (-1))).done he
  exact ⟨_,fun k _ => wideLine_ok D s w k (Dots.Atlas.span s k),by push_cast at hz; linarith⟩

end XY.Square.Layers.Both.Atlas
