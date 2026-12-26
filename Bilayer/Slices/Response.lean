module

public import Bilayer.Slices.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # Only split the explicitly regrouped contractions -/

def partialTrace (m : ℕ) (F : ℕ → Rows) (V : Plan) :=
  separate (early m F) ++ later m V

variable {F : ℕ → Rows}

theorem eval_partial (h : LocalMatch m F V) (n : ℕ) (z t : ℝ) :
    interpret n z t (partialTrace m F V) = interpret n z t V := by
  rw [partialTrace,calc_join,eval_separate,← calc_join]
  exact h.recover n z t

theorem paid_partial (hr : Domain s z t) (h : Paid s n z t V) (m : ℕ) (F : ℕ → Rows) :
    Paid s n z t (partialTrace m F V) :=
  (paid_separate hr _ _).append (fun a ha => h a (List.mem_filter.mp ha).1)

def responsePlan (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) : Plan :=
  let H := partialTrace m F (rawLoss X Y Z)
  flipSign [seedItem] ++ flipSign (rotateEnds X) ++ flipSign (rotateEnds Y) ++
    rotateEnds Z ++ couple scatter X Y ++ hops X ++ hops Y ++
    flipSign (timesPlan [seedItem] (cutZ Z)) ++ flipSign H ++
    flipSign (timesPlan (correction X Y Z) H)

theorem eval_response (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hF : LocalMatch m F (rawLoss X Y Z)) :
    interpret n z t (responsePlan m F X Y Z) =
      twice z 0 (ex n) (interpret n z t X) (interpret n z t Y) (interpret n z t Z) := by
  have ax : ∀ a ∈ X, usable c (table a.rows) := fun a ha => (hx a ha).1
  have ay : ∀ a ∈ Y, usable c (table a.rows) := fun a ha => (hy a ha).1
  have az : ∀ a ∈ Z, usable c (table a.rows) := fun a ha => (hw a ha).1
  simp only [responsePlan,correction,calc_join,calc_minus',calc_turn hc hz t ax,
    calc_turn hc hz t ay,calc_turn hc hz t az,eval_scattered hc hz t hx hy,calc_hops hc hz t ax,
    calc_hops hc hz t ay,calc_product',eval_partial hF,eval_loss hc hz t hx hy hw,
    eval_cutZ hc hz t hw,calc_cons',calc_empty,add_zero,eval_seed,twice,map_add]
  ring

theorem paid_response (hc : c.Fits n) (hr : Domain s z t)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hu : Paid s n z t X) (hv : Paid s n z t Y) (hz : Paid s n z t Z)
    (m : ℕ) (F : ℕ → Rows) : Paid s n z t (responsePlan m F X Y Z) := by
  have px := hu.turn hc hr.pos (fun a ha => (hx a ha).1)
  have py := hv.turn hc hr.pos (fun a ha => (hy a ha).1)
  have pz := hz.turn hc hr.pos (fun a ha => (hw a ha).1)
  obtain ⟨p₁,p₂⟩ := paid_matched hc hr hx hy hu hv
  have sx := paid_hops hc hr.pos (Or.inl ⟨rfl,rfl⟩) hx hu
  have sy := paid_hops hc hr.pos (Or.inr ⟨rfl,rfl⟩) hy hv
  have pm : Paid s n z t [seedItem] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact item_paid hr _ _ _
  have pf := paid_cutZ hr n Z
  have ph := paid_partial hr (pf.append p₁) m F
  have pc : Paid s n z t (correction X Y Z) := ((hu.neg.append hv.neg).append hz.neg).append (hu.mul hv)
  exact ((((((((pm.neg.append px.neg).append py.neg).append pz).append p₂).append sx).append sy).append
    (pm.mul pf).neg).append ph.neg).append (pc.mul ph).neg

end Bilayer.Triplet.Cluster.Diagram.Slices
