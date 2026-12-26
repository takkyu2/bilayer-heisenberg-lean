module

public import Bilayer.Duplex.Price
public import Bilayer.Duplex.Pages

/-! A single checked coefficient of a charged series can be transferred to the two-layer dictionary. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Sheet
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Dots (Index Report Means)
open Dots.Atlas (Slice spread agrees)
open Both.Atlas (Amount)
variable {D E : Index} {n : ℕ} {w : World} {x : ℝ}

def collected (D : Index) (n : ℕ) (w : World) (s : Slice) :=
  ∑ k ∈ range n, Atlas.subtotal D s w k (Dots.Atlas.span s k)

theorem collected_amount (D n w s) : Amount D n (spread s) w (collected D n w s) :=
  ⟨_,fun k _ => Atlas.wideLine_ok D s w k (Dots.Atlas.span s k),rfl⟩

theorem same_amount {r : Report} {s : Slice} (h : Means (value E w) r x)
    (he : agrees D n s (some E) r) : x = collected D n w s := by
  have hz := (h.add ((Atlas.gathered_ok D s (some E) w n).mul (-1))).done he
  push_cast at hz
  unfold collected
  linarith

def item (a : Series) (j : ℕ) := a[j]?.getD Dots.blank

theorem six_terms (a : Series) (ha : a.length = 6) :
    a = [item a 0, item a 1, item a 2, item a 3, item a 4, item a 5] := by
  rcases a with _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [item] at ha ⊢

def Combined (D : Index) (n : ℕ) (p q r s t u : Slice) (f : World → ℝ) :=
  ∀ᶠ w in large,
    f w = collected D n w p + w.g*collected D n w q + w.g^2*collected D n w r +
      w.g^3*collected D n w s + w.g^4*collected D n w t + w.g^5*collected D n w u

theorem combine {v : Series} {p q r s t u : Slice} {f : World → ℝ}
    (hf : Charges E v f) (hv : v.length = 6)
    (hp : agrees D n p (some E) (item v 0)) (hq : agrees D n q (some E) (item v 1))
    (hr : agrees D n r (some E) (item v 2)) (hs : agrees D n s (some E) (item v 3))
    (ht : agrees D n t (some E) (item v 4)) (hu : agrees D n u (some E) (item v 5)) :
    Combined D n p q r s t u f := by
  filter_upwards [hf] with w hw
  rw [six_terms v hv] at hw
  simp only [Spent] at hw
  obtain ⟨a,_,ha,⟨b,_,hb,⟨c,_,hc,⟨d,_,hd,⟨e,_,he,⟨h,_,hh,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,h'⟩ := hw
  rw [h',same_amount ha hp,same_amount hb hq,same_amount hc hr,
    same_amount hd hs,same_amount he ht,same_amount hh hu]
  ring

end XY.Square.Layers.Both.Sheet
