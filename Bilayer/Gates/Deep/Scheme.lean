module

public import Bilayer.Gates.Deep.Records

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

namespace Deep

set_option maxHeartbeats 420000

variable {L : List ℕ} {X Y Z : Plan} {F : ℕ → Rows}

def delayed (m : ℕ) (A : Ledger) : Ledger := A.filter fun a => Nat.ble (m+1) a.term.deg

theorem delayed_terms (m : ℕ) (A : Ledger) : terms (delayed m A) = later m (terms A) := by
  simp [terms,delayed,later,List.filter_map,comp_def]

/-- Pay for the low-degree contraction after collecting like terms. For high
degrees keep the bound for the contraction of the two original factors. -/
def traceList (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) : Ledger :=
  marked L (reprice (separate (early m F)) ++ later m (cutZ Z)) ++
  delayed m (joinLedger L contractBill Weighted.erase X Y)

def adjustList (L : List ℕ) (X Y Z : Plan) : Ledger :=
  reversed (marked L (X ++ Y ++ Z)) ++ joinLedger L (fun _ => productFee) timesItem X Y

def scheme (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) : Plan :=
  let H := traceList L m F X Y Z
  flipSign [seedItem] ++ flipSign (rotateEnds X) ++ flipSign (rotateEnds Y) ++
    rotateEnds Z ++ couple (spread L) X Y ++ turns L X ++ turns L Y ++
    flipSign (timesPlan [seedItem] (cutZ Z)) ++ flipSign (terms H) ++
    flipSign (tensor (adjustList L X Y Z) H)

theorem trace_terms (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    terms (traceList L m F X Y Z) = tracePlan m F (cutZ Z ++ couple (leftRight L) X Y) := by
  simp only [traceList,shown_append,shown_marked,delayed_terms,join_terms,tracePlan,leftRight,
    later,List.filter_append,List.append_assoc]

theorem support_trace (hr : Domain s z t) (hc : c.Fits n) (hd : allowed c L)
    (m : ℕ) (F : ℕ → Rows) (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (Z : Plan) :
    Supported s n z t (traceList L m F X Y Z) :=
  (use_marked hr n L _).join fun a ha => support_contract hc hr hd hx hy a (List.mem_filter.mp ha).1

theorem support_adjust (hr : Domain s z t) (n : ℕ) (L : List ℕ) (X Y Z : Plan) :
    Supported s n z t (adjustList L X Y Z) :=
  (use_marked hr n L _).minus.join (support_product hr n L X Y)

theorem pay_scheme (hc : c.Fits n) (hr : Domain s z t) (hd : allowed c L)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hu : Paid s n z t X) (hv : Paid s n z t Y) (hz : Paid s n z t Z)
    (m : ℕ) (F : ℕ → Rows) : Paid s n z t (scheme L m F X Y Z) := by
  have px := hu.turn hc hr.pos (fun a ha => (hx a ha).1)
  have py := hv.turn hc hr.pos (fun a ha => (hy a ha).1)
  have pz := hz.turn hc hr.pos (fun a ha => (hw a ha).1)
  obtain ⟨p₁,p₂⟩ := pay_pair hc hr L hx hy
  have sx := pay_turns hc hr hd (Or.inl ⟨rfl,rfl⟩) hx
  have sy := pay_turns hc hr hd (Or.inr ⟨rfl,rfl⟩) hy
  have pm : Paid s n z t [seedItem] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact item_paid hr _ _ _
  have pf := paid_cutZ hr n Z
  have ph := paid_tracePlan hr (pf.append p₁) m F
  rw [← trace_terms] at ph
  have pc := pay_tensor (support_adjust hr n L X Y Z) (support_trace hr hc hd m F hx hy Z)
  exact ((((((((pm.neg.append px.neg).append py.neg).append pz).append p₂).append sx).append sy).append
    (pm.mul pf).neg).append ph.neg).append pc.neg

theorem same_scheme (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    Same (scheme L m F X Y Z) (Overlap.invoice m F X Y Z) := by
  have hx := Same.id X
  have hy := Same.id Y
  have hz := Same.id Z
  have h₀ := Same.id [seedItem]
  have h₁ : Same (terms (traceList L m F X Y Z)) (tracePlan m F (rawLoss X Y Z)) := by
    rw [trace_terms]
    have h := unchanged (f:=leftRight L) (f':=Weighted.erase) hx hy (by intros; exact ⟨rfl,rfl⟩)
    exact (Same.id (reprice (separate (early m F)))).append ((hz.cut.append h).keep (fun j => Nat.ble (m+1) j))
  have h₂ : Same (terms (adjustList L X Y Z)) (correction X Y Z) := by
    simp only [adjustList,shown_append,terms_minus,shown_marked,join_terms]
    rw [show flipSign (X ++ Y ++ Z) = flipSign X ++ flipSign Y ++ flipSign Z by simp [flipSign]]
    exact ((hx.neg.append hy.neg).append hz.neg).append (unchanged (f:=pricedMul L) (f':=timesItem) hx hy (by intros; exact ⟨rfl,rfl⟩))
  have h₃ := unchanged (f:=spread L) (f':=scatter) hx hy (by intros; simp only [spread,rebill,revise,scatter,fuse,rot,timesItem,negate,Weighted.erase,Weighted.reduce,and_self])
  have h₄ := compose (same_tensor (adjustList L X Y Z) (traceList L m F X Y Z)) (h₂.mul h₁)
  exact ((((((((h₀.neg.append hx.turn.neg).append hy.turn.neg).append hz.turn).append h₃).append
    (same_turns L hx)).append (same_turns L hy)).append (h₀.mul hz.cut).neg).append h₁.neg).append h₄.neg

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
