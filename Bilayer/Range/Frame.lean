module

public import Bilayer.Range.Network

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

open Pauli.Patch (Inside q_inj)

variable {a : Atlas} {c : Chart P} {r : Cells P} {b : Bool} {l t L : List Pin}
  {M : List Cell} {z : ℕ → ℕ} {y m : ℕ}

/-! # Restricting each sign sum to the actual 5-site star and a list of exterior sites -/

structure Laid (a : Atlas) (c : Chart P) (r : Cells P) : Prop where
  loc (i) : c i = place r (a i).2 (a i).1
  size (i) : Inside 3 (a i).1

def Footprint (a : Atlas) (b : Bool) (L : List Pin) (M : List Cell) : Prop :=
  L.Nodup ∧ M.Nodup ∧ (∀ i ∈ L, (a i).2 = b) ∧
  (∀ v ∈ M, Inside 5 v) ∧
  (∀ i ∈ L, ∀ u ∈ diamond, (a i).1 + u ∈ M) ∧
  (∀ i, (a i).2 = !b → (a i).1 ∈ M)

section
attribute [-instance] Classical.propDecidable
instance (a : Atlas) (b : Bool) (L : List Pin) (M : List Cell) :
    Decidable (Footprint a b L M) := by
  unfold Footprint Inside
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance
end

theorem Laid.shade (h : Laid a c r) (i : Pin) : (c i).2 = (a i).2 := by rw [h.loc]; rfl

theorem Laid.tint (h : Laid a c r) (g : Footprint a b L M) (hl : l ⊆ L) :
    Tint c l b := fun i hi => (h.shade i).trans (g.2.2.1 i (hl hi))

theorem Laid.equal (h : Laid a c r) (hw : Large P 16) {i : Pin} {v : Cell}
    (hv : Inside 5 v) : c i = place r b v ↔ a i = (v,b) := by
  have hi := h.size i
  have he {u w : Cell} (hu : Inside 3 u) (hw' : Inside 5 w)
      (he : q P u = q P w) : u = w := by
    apply q_inj (n:=8) hw _ _ he <;> unfold Inside at * <;> omega
  rw [h.loc]
  simp only [place,Prod.mk.injEq,add_right_inj,Prod.ext_iff (x:=a i)]
  exact and_congr_left' ⟨he hi hv,fun h => by rw [h]⟩

def points (r : Cells P) (b : Bool) (L : List Pin) (M : List Cell) (c : Chart P) :=
  L.map c ++ M.map (place r (!b))

theorem points_nodup (h : Laid a c r) (hw : Large P 16) (g : Footprint a b L M) :
    (points r b L M c).Nodup := by
  refine List.nodup_append.mpr ⟨g.1.map c.injective,?_,?_⟩
  · rw [List.nodup_map_iff_inj_on g.2.1]
    intro v hv w hw' he
    have hi := g.2.2.2.1 v hv
    have hj := g.2.2.2.1 w hw'
    apply place_inj hw _ _ he <;> unfold Inside at * <;> omega
  · intro i hi j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    intro he
    have hc : b = !b := (h.tint g (List.Subset.refl _) k hk).symm.trans (congrArg Prod.snd he)
    cases b <;> simp at hc

theorem points_off
    (hl : l ⊆ L) {j : Site P} (hj : j ∉ points r b L M c) :
    j ∉ marked c l := by
  intro h₁
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h₁
  exact hj (List.mem_append_left _ (List.mem_map_of_mem (hl (List.mem_toFinset.mp hi))))

theorem facing {j : Site P} (h : Laid a c r) (g : Footprint a b L M)
    (hj : j ∉ points r b L M c) (hb : j.2 ≠ b) : ¬ ∃ i, c i = j := by
  rintro ⟨i,rfl⟩
  have he : (a i).2 = !b := (h.shade _).symm.trans (Bool.eq_not_of_ne hb)
  apply hj
  rw [h.loc i,he]
  exact List.mem_append_right _ (List.mem_map_of_mem (g.2.2.2.2.2 _ he))

end Bilayer.Range
