module

public import Bilayer.Stamp.Labels
public import Bilayer.Stamp.Reindex
public import Bilayer.Stamp.Pull

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

theorem Covers.place (h : Covers α L i j) (r : Rung n) (b : Bool) :
    Covers ((Equiv.optionCongr (Diagram.place r b)) ∘ α) L
      (Diagram.place r b i) (Diagram.place r b j) := by
  intro k hk
  obtain ⟨⟨a,d⟩,_,rfl⟩ := mem_image.mp hk
  let f := (if b then !a else a, d)
  have he : contact (Diagram.place r b i) (a,d) = Diagram.place r b (contact i f) := by
    cases b <;> cases a <;> cases d <;>
      simp [Diagram.place,contact,lattice,f,flipAxis,sub_eq_add_neg,add_assoc] <;> rfl
  rw [he]
  intro hn
  obtain ⟨k,hk,he⟩ := h (contact i f) (mem_image.mpr ⟨f,mem_univ _,rfl⟩)
    (fun hc => hn (congrArg _ hc))
  refine ⟨k,hk,?_⟩
  rw [Function.comp_apply,he]
  rfl

variable {z u t : ℝ} {s : Weighted.Units} {V : Plan} {C : BellVec n}

def Represents (s : Weighted.Units) (z t u : ℝ) (V : Plan) (L K : List ℕ)
    (C : BellVec n) (i j : Rung n) : Prop :=
  ∃ α : Cell → Option (Rung n), Covers α L i j ∧ Covers α K j i ∧
    ValidAt s α z t V ∧ readAt α z t V = Marker.invoice z u i j C

theorem Represents.place (h : Represents s z t u V L K C i j) (hz : 0 < z)
    (hc : Invariant C) (r : Rung n) (b : Bool) :
    Represents s z t u V L K C (Diagram.place r b i) (Diagram.place r b j) := by
  obtain ⟨α,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨_,h₁.place r b,h₂.place r b,h₃.reindex hz _,?_⟩
  rw [← pull_readAt hz,h₄,pull_invoice hz,hc r b]
end Bilayer.Triplet.Cluster.Stamp
