module

public import Bilayer.Overlap.Same

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Slices

/-! # Use the four-rung norm for both the bands and the local trace -/

variable {k : ℕ} {F : ℕ → Rows} {X Y Z : Plan}

def tracePlan (m : ℕ) (F : ℕ → Rows) (V : Plan) :=
  reprice (separate (early m F)) ++ later m V


theorem eval_tracePlan (h : LocalMatch m F V) (n : ℕ) (z t : ℝ) :
    interpret n z t (tracePlan m F V) = interpret n z t V := by
  rw [tracePlan,calc_join,reprice_eval,eval_separate,← calc_join]
  exact h.recover n z t

theorem paid_tracePlan (hr : Domain s z t) (h : Paid s n z t V) (m : ℕ) (F : ℕ → Rows) :
    Paid s n z t (tracePlan m F V) :=
  (paid_reprice hr _ _).append (fun a ha => h a (List.mem_filter.mp ha).1)

def invoice (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) : Plan :=
  let H := tracePlan m F (rawLoss X Y Z)
  flipSign [seedItem] ++ flipSign (rotateEnds X) ++ flipSign (rotateEnds Y) ++
    rotateEnds Z ++ couple scatter X Y ++ hops X ++ hops Y ++
    flipSign (timesPlan [seedItem] (cutZ Z)) ++ flipSign H ++
    flipSign (timesPlan (correction X Y Z) H)

theorem eval_invoice (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hF : LocalMatch m F (rawLoss X Y Z)) :
    interpret n z t (invoice m F X Y Z) =
      twice z 0 (ex n) (interpret n z t X) (interpret n z t Y) (interpret n z t Z) := by
  have ax : ∀ a ∈ X, usable c (table a.rows) := fun a ha => (hx a ha).1
  have ay : ∀ a ∈ Y, usable c (table a.rows) := fun a ha => (hy a ha).1
  have az : ∀ a ∈ Z, usable c (table a.rows) := fun a ha => (hw a ha).1
  simp only [invoice,correction,calc_join,calc_minus',calc_turn hc hz t ax,
    calc_turn hc hz t ay,calc_turn hc hz t az,eval_scattered hc hz t hx hy,calc_hops hc hz t ax,
    calc_hops hc hz t ay,calc_product',eval_tracePlan hF,eval_loss hc hz t hx hy hw,
    eval_cutZ hc hz t hw,calc_cons',calc_empty,add_zero,eval_seed,twice,map_add]
  ring

theorem paid_invoice (hc : c.Fits n) (hr : Domain s z t)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hu : Paid s n z t X) (hv : Paid s n z t Y) (hz : Paid s n z t Z)
    (m : ℕ) (F : ℕ → Rows) : Paid s n z t (invoice m F X Y Z) := by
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
  have ph := paid_tracePlan hr (pf.append p₁) m F
  have pc : Paid s n z t (correction X Y Z) := ((hu.neg.append hv.neg).append hz.neg).append (hu.mul hv)
  exact ((((((((pm.neg.append px.neg).append py.neg).append pz).append p₂).append sx).append sy).append
    (pm.mul pf).neg).append ph.neg).append (pc.mul ph).neg

theorem Same.loss {X' Y' Z' : Plan} (hx : Same X X') (hy : Same Y Y') (hz : Same Z Z') :
    Same (rawLoss X Y Z) (rawLoss X' Y' Z') :=
  hz.cut.append (hx.cross hy (F:=erase) (by intros; exact ⟨rfl,rfl⟩))

theorem Same.trace {W : Plan} (h : Same V W) (m : ℕ) (F : ℕ → Rows) :
    Same (tracePlan m F V) (partialTrace m F W) :=
  (same_reprice (separate (early m F))).append (h.keep (fun j => Nat.ble (m+1) j))

theorem Same.correct {X' Y' Z' : Plan} (hx : Same X X') (hy : Same Y Y') (hz : Same Z Z') :
    Same (correction X Y Z) (correction X' Y' Z') :=
  ((hx.neg.append hy.neg).append hz.neg).append (hx.mul hy)

theorem Same.sc {X' Y' : Plan} (hx : Same X X') (hy : Same Y Y') :
    Same (couple scatter X Y) (couple scatter X' Y') :=
  hx.cross hy (F:=scatter) (by intros; simp only [scatter,fuse,rot,timesItem,negate,Weighted.erase,Weighted.reduce,and_self])

theorem Same.bulk {X' Y' Z' H H' : Plan} (hx : Same X X') (hy : Same Y Y') (hz : Same Z Z')
    (h₁ : Same H H') (B : Plan) :
    Same
     (flipSign B ++ flipSign (rotateEnds X) ++ flipSign (rotateEnds Y) ++
       rotateEnds Z ++ couple scatter X Y ++ hops X ++ hops Y ++
       flipSign (timesPlan B (cutZ Z)) ++ flipSign H ++ flipSign (timesPlan (correction X Y Z) H))
     (flipSign B ++ flipSign (rotateEnds X') ++ flipSign (rotateEnds Y') ++
       rotateEnds Z' ++ couple scatter X' Y' ++ hops X' ++ hops Y' ++
       flipSign (timesPlan B (cutZ Z')) ++ flipSign H' ++ flipSign (timesPlan (correction X' Y' Z') H')) := by
  have h₀ := Same.id B
  have h₂ := hx.correct hy hz
  have h₃ := hx.sc hy
  exact ((((((((h₀.neg.append hx.turn.neg).append hy.turn.neg).append hz.turn).append h₃).append
     hx.hop).append hy.hop).append (h₀.mul hz.cut).neg).append h₁.neg).append (h₂.mul h₁).neg

theorem Same.invoice_eq {X' Y' Z' : Plan} (hx : Same X X') (hy : Same Y Y') (hz : Same Z Z')
    (m : ℕ) (F : ℕ → Rows) :
    Same (invoice m F X Y Z) (responsePlan m F X' Y' Z') :=
  hx.bulk hy hz ((hx.loss hy hz).trace m F) [seedItem]

def fresh (m : ℕ) (V : Plan) := reprice (bands m V)

def response' (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  invoice k F (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))

theorem keeps (m k : ℕ) (F : ℕ → Rows) (L : Records) :
    Same (response' m k F L) (Slices.response m k F L) :=
  Same.invoice_eq (same_reprice (bands m (xs L))) (same_reprice (bands m (ys L)))
    (same_reprice (bands m (ws L))) k F

theorem response_valid (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (hf : LocalMatch k F (kernelPlan m L)) :
    Valid n z t (runPlan s (response' m k F L)) ∧
    copies n (calcSum n z t (runPlan s (response' m k F L))) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L))) := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  have hf' : LocalMatch k F (rawLoss (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))) := by
    have he := Same.loss (same_reprice (bands m (xs L))) (same_reprice (bands m (ys L)))
      (same_reprice (bands m (ws L)))
    intro j hj u v
    unfold fresh
    rw [he.rows]
    exact hf j hj u v
  refine ⟨paid_iff.mp (paid_invoice hc hr (side_reprice (side_bands ha m)) (side_reprice (side_bands hb m)) (span_reprice (span_bands hw m))
    (paid_reprice hr _ _) (paid_reprice hr _ _)
    (paid_reprice hr _ _) k F),?_⟩
  obtain ⟨hx,hy,hz⟩ := h.actual hs hc hr.pos t
  rw [calc_eq,response',fresh,fresh,fresh,eval_invoice hc hr.pos t (side_reprice (side_bands ha m)) (side_reprice (side_bands hb m)) (span_reprice (span_bands hw m)) hf',
    reprice_eval,reprice_eval,reprice_eval,eval_bands,eval_bands,eval_bands,← formula hr.pos (east_ne n) hx hy hz,map_smul,
    vacuum_eq z (show Invariant (centre n z t (Compact.expand (raw L))) from invariant_copies _)]

end Bilayer.Triplet.Cluster.Diagram.Overlap
