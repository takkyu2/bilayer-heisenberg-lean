module

public import Bilayer.Reduction.Lookup
public import Bilayer.Reduction.Channels
public import XXZ.AtlasArea

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasArea. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

variable {F : Dots.Atlas.Family} {p q : Dots.Atlas.Region}

theorem single_ok (B D s X Y i c) :
    Comes D (Dots.Atlas.single B D s X Y i c) (fun w => (c:ℝ)*full w (Dots.tile X) (Dots.tile Y)) := by
  simp only [Dots.Atlas.single,cond_eq_ite,beq_iff_eq]
  split
  · subst c
    simp only [Int.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => Dots.means_blank
  exact (query_ok B D s X Y i).mul _

theorem entrySum_ok (B D s X l z i) :
    Comes D (Dots.Atlas.entrySum B D s X l z i)
      (fun w => Dots.Atlas.onImages (fun Y => full w (Dots.tile X) (Dots.tile Y)) l z) := by
  induction l generalizing z i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih =>
    cases z with
    | nil => exact Eventually.of_forall fun _ => Dots.means_blank
    | cons c u => exact (single_ok B D s X a i c).add (ih _ (i+1))

theorem cell_ok (B D s a b i) (hb : ∀ c ∈ F, Dots.Atlas.Valid c.mode (b.part c)) :
    Comes D (Dots.Atlas.cell B D s F a b i) (fun w => bond F w a b) := by
  filter_upwards [entrySum_ok B D s a.site b.images (Dots.Atlas.coefficients a b F) i] with w hw
  rw [← coefficients_ok a b hb]
  exact hw

theorem across_ok (B D s d a i) (hq : Dots.Atlas.Good F q) :
    Comes D (Dots.Atlas.across B D s F d a q i) (fun w => Dots.total q fun b => bond F w a b) := by
  induction q generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons b l ih =>
    exact (cell_ok B D s a b i fun c hc => hq c hc _ List.mem_cons_self).add
      (ih (i+d) fun c hc z hz => hq c hc z (List.mem_cons_of_mem _ hz))

theorem panel_ok (B D s d p i) (hq : Dots.Atlas.Good F q) :
    Comes D (Dots.Atlas.panel B D s F d q p i) (fun w => blockForm F w p q) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a p ih => exact (across_ok B D s d a i hq).add (ih _)

theorem triangle_ok (B D s d i) (hf : Dots.Atlas.Certified F) (hp : Dots.Atlas.Good F p) :
    Comes D (Dots.Atlas.triangle B D s F d p i) (fun w => blockForm F w p p) := by
  induction p generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a p ih =>
    have ht : Dots.Atlas.Good F p := fun c hc z hz => hp c hc z (List.mem_cons_of_mem _ hz)
    have ha := cell_ok (F:=F) B D s a a i fun c hc => hp c hc _ List.mem_cons_self
    have hh := (ha.add ((across_ok B D s d a (i+d) ht).mul 2)).add
      (ih (i+d*(p.length+1)) ht)
    filter_upwards [hh] with w hw
    have he : blockForm F w (a::p) (a::p) =
        bond F w a a + ((2:ℤ):ℝ) * Dots.total p (bond F w a) + blockForm F w p p := by
      simp only [blockForm,Dots.total_cons,Dots.total_add]
      rw [show Dots.total p (fun b => bond F w b a) = Dots.total p (bond F w a) from
        Dots.total_eq fun b hb => bond_symm hf ht hp hb List.mem_cons_self w]
      push_cast
      ring
    rw [he]
    exact hw

end XY.Square.Layers.Atlas
