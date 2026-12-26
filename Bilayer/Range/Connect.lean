module

public import Bilayer.Range.Port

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

variable {S : Sheet} {v : Cell} {o : Port}

theorem inside_eq (h : Laid a c r) (g : Footprint a b L M) {i : Pin} (hi : i ∈ L) :
    half c (long z P) b l t y m (c i) = inside b l y m i := by
  have he := (h.shade i).trans (g.2.2.1 i hi)
  simp [half,he,inside,marked_at,tick,assign_at,signPart]

theorem Port.shape_eq (h : Laid a c r) (hw : Large P 16)
    (g : Footprint a b L M) (hl : l ⊆ L) (hv : v ∈ M)
    (ho : o.Valid a b L v) (w : Bool) :
    field c (long z P) (marked c l) m (place r (!b) v) w = o.shape z l m w := by
  have h₁ (i : Pin) (hi : i ∈ L) :
      long z P (c i) (place r (!b) v) = knobs z (label (v-(a i).1)) := by
    rw [h.loc i,g.2.2.1 i hi,long_place z hw r b (h.size i) (g.2.2.2.1 v hv)]
  rw [field,marked,prod_map,Port.shape,ho.2,List.map_map,← List.prod_toFinset _ g.1]
  have hs : l.toFinset = L.toFinset.filter (fun i => i ∈ l) := by
    ext i
    simp only [List.mem_toFinset,mem_filter]
    exact ⟨fun hi => ⟨hl hi,hi⟩,fun hi => hi.2⟩
  rw [hs,prod_filter]
  exact prod_congr rfl fun i hi => by simp [ray,h₁ i (List.mem_toFinset.mp hi),assign_at]

theorem outside_eq (h : Laid a c r) (hw : Large P 16)
    (g : Footprint a b L M) (hl : l ⊆ L) (hv : v ∈ M) (ho : o.Valid a b L v) :
    half c (long z P) b l t y m (place r (!b) v) = outside z b l t y m o := by
  let j := place r (!b) v
  have hp (i) : o.pin = some i ↔ c i = j :=
    (ho.1 i).trans (h.equal hw (g.2.2.2.1 v hv)).symm
  have h₁ : j.2 ≠ b := by simp [j,place]
  have h₂ : j ∉ marked c l := fun hu => h₁ ((h.tint g hl).color hu)
  dsimp [j] at hp h₁ h₂
  by_cases he : present o.pin t = true
  · have ht := (present_ok c _ _ hp t).mpr he
    simp [half,h₂,ht,outside,he]
  have ht := mt (present_ok c _ _ hp t).mp he
  rw [outside,ite_eq_right he,half,ite_eq_right h₂,ite_eq_left ⟨h₁,ht⟩,freeField,
    Port.shape_eq h hw g hl hv ho,Port.shape_eq h hw g hl hv ho]
  simp only [tick,tagged_ok c o.pin _ hp,signPart]
  rfl

end Bilayer.Range
