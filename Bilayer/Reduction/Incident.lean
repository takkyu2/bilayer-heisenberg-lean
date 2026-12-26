module

public import Bilayer.Reduction.Surface
public import XXZ.DotsIncident
public import Bilayer.Reduction.Reflection

/-! Only the planar edges meeting the column are needed. The rung sum is kept explicit. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Dots (Fit)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}

theorem plus_step (n : ℕ) (b : Bool) :
    Bilayer.wrap n (step b) = Bilayer.lattice n b := by cases b <;> rfl

def sendEdge (w : World) (e : Dots.Edge) : Bilayer.Rung w.L × Bool :=
  (Bilayer.wrap w.L e.1,e.2)

theorem wrap_local (x y : Cell) : ∀ᶠ w in large,
    Bilayer.wrap w.L x = Bilayer.wrap w.L y → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [apart h] with w hw e
  exact False.elim (hw (congrArg lower e))

theorem sends {l : List Dots.Edge} (h : l.Nodup) :
    ∀ᶠ w in large, (l.map (sendEdge w)).Nodup := by
  have hi : ∀ᶠ w in large, ∀ a ∈ l, ∀ b ∈ l,
      Bilayer.wrap w.L a.1 = Bilayer.wrap w.L b.1 → a.1 = b.1 :=
    Dots.all_in fun a _ => Dots.all_in fun b _ => wrap_local _ _
  filter_upwards [hi] with w hw
  exact h.map_on fun a ha b hb he => Prod.ext (hw a ha b hb (congrArg Prod.fst he))
    (congrArg (fun z : Bilayer.Rung w.L × Bool => z.2) he)

theorem missing {l : List Dots.Edge} {u : List Cell} {e : Bilayer.Rung w.L × Bool}
    (h : Dots.covers u l) (he : e ∉ l.map (sendEdge w)) (x) (hx : x ∈ u) :
    lower e.1 ≠ point w x ∧ lower (e.1 + Bilayer.lattice w.L e.2) ≠ point w x := by
  have hu := List.all_eq_true.mp (List.all_eq_true.mp h x hx) e.2 (by cases e.2 <;> simp)
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hu
  constructor
  · intro h'
    exact he (List.mem_map.mpr ⟨_,hu.1,Prod.ext (congrArg Prod.fst h').symm rfl⟩)
  intro h'
  refine he (List.mem_map.mpr ⟨_,hu.2,Prod.ext ?_ rfl⟩)
  change Bilayer.wrap w.L (x-step e.2) = e.1
  rw [map_sub,plus_step]
  exact sub_eq_iff_eq_add.mpr (congrArg Prod.fst h').symm

theorem lower_ne (r : Bilayer.Rung n) (d : Bool) :
    lower r ≠ lower (r + Bilayer.lattice n d) := fun he =>
  Bilayer.lattice_ne_zero n d (add_eq_left.mp (congrArg Prod.fst he).symm)

theorem column_sum {l : List Dots.Edge} {B : Dots.Tile}
    (hf : Fit B) (ho : Dots.odd B) (hn : l.Nodup) (hc : Dots.covers B.2 l) :
    ∀ᶠ w in large, Dots.total l (fun e => full w (Dots.fromEdge e) B) + w.g * (∑ r, rung w B r) = 0 := by
  have hL : ∀ᶠ w in large, 0 < w.L :=
    (show Tendsto World.L large atTop from tendsto_comap).eventually (eventually_gt_atTop 0)
  filter_upwards [sends hn,part_adjoint hf .z,hL] with w hw h' hn'
  rw [ite_eq_left ho] at h'
  have he : Dots.total l (fun e => full w (Dots.fromEdge e) B) =
      Dots.total (l.map (sendEdge w)) (planar w B) := by
    rw [Dots.total_map]
    apply Dots.total_eq
    intro e _
    have ht : point w (e.1+step e.2) =
        lower (Bilayer.wrap w.L e.1 + Bilayer.lattice w.L e.2) := by
      simp only [point,vertex,map_add,plus_step,lower]
    have hd : point w e.1 ≠ point w (e.1+step e.2) := by
      rw [ht]
      exact lower_ne _ _
    rw [Dots.fromEdge,bond_column w _ _ hd,link,ht]
    rfl
  rw [he,Dots.total,← List.sum_toFinset _ hw,Finset.sum_subset (Finset.subset_univ _)]
  · rw [add_comm]
    simpa only [Bilayer.cost,ite_eq_right hn'.ne',one_mul] using both_sheets h'
  intro e _ hne
  have hd := missing hc (mt List.mem_toFinset.mpr hne)
  exact outside (lower_ne _ _) (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) h'

end XY.Square.Layers
