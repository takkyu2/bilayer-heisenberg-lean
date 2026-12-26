module

public import Bilayer.Diagram.Chart

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Extracting the partner of a marked leg -/

def pluck (a : Cell) : Net → Option (Cell × Net)
  | [] => none
  | p::w =>
    if a = p.1 then some (p.2,w)
    else if a = p.2 then some (p.1,w)
    else (pluck a w).map fun q => (q.1,p::q.2)

variable {a b : Cell} {w v : Net}

theorem pluck_none (h : pluck a w = none) : a ∉ ends w := by
  induction w with
  | nil => simp [ends]
  | cons p w ih =>
    rw [pluck] at h
    split_ifs at h with h₁ h₂
    rw [show ends (p::w) = p.1::p.2::ends w from rfl]
    simpa [h₁,h₂] using ih (Option.map_eq_none_iff.mp h)

theorem pluck_some (h : pluck a w = some (b,v)) :
    (ends w).Perm (a::b::ends v) ∧
    ∀ (n : ℕ) (z : ℝ), localNet n z w =
      cord z (wrap n a) (wrap n b) * localNet n z v := by
  induction w generalizing v with
  | nil => simp [pluck] at h
  | cons p w ih =>
    rw [pluck] at h
    rw [show ends (p::w) = p.1::p.2::ends w from rfl]
    split_ifs at h with h₁ h₂
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by rw [h₁],fun _ _ => by rw [h₁]; rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨by rw [h₂]; exact List.Perm.swap .., fun n z => ?_⟩
      rw [h₂,cord_swap]; rfl
    cases h' : pluck a w with
    | none => simp [h'] at h
    | some q =>
      rcases q with ⟨d,s⟩
      rw [h',Option.map_some] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hp,he⟩ := ih h'
      constructor
      · have h₂ := hp.cons p.2 |>.cons p.1
        exact h₂.trans (List.Perm.append_right (ends s)
          (List.perm_append_comm (l₁:=[p.1,p.2]) (l₂:=[a,d])))
      intro n z
      simp only [localNet,weave_cons]
      rw [show weave z (wrap n) w = _ from he n z,mul_left_comm]
      rfl

end Bilayer.Triplet.Cluster.Diagram
