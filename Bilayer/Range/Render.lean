module

public import Bilayer.Range.Connect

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

variable {S : Sheet}

theorem Aligned.match_rows {N : List Cell} (h : Aligned a b L N S)
    (f : Cell → ℂ) (g : Port → ℂ)
    (he : ∀ v ∈ N, ∀ o, o.Valid a b L v → f v = g o) :
    N.map f = S.map g := by
  induction N generalizing S with
  | nil =>
    cases S
    · rfl
    exact False.elim h
  | cons v N ih =>
    cases S with
    | nil => exact False.elim h
    | cons o S =>
      rw [Aligned] at h
      rw [List.map_cons,List.map_cons,he v (List.mem_cons_self ..) o h.1]
      exact congrArg _ (ih h.2 (fun w hw => he w (List.mem_cons_of_mem _ hw)))

theorem compact_eq (h : Laid a c r) (hw : Large P 16) (hz : z 8 = 0)
    (hv : Value a b L S M) (hl : l ⊆ L) :
    part c (long z P) b l t y = compact z b L S l t y := by
  rw [part,compact]
  apply congrArg List.sum
  refine List.map_congr_left fun m _ => ?_
  rw [half_restrict h hw hv.1 hz hl]
  have h₁ := List.map_congr_left (l:=L)
    (f:=fun i => half c (long z P) b l t y m (c i))
    (g:=inside b l y m) (fun _ hi => inside_eq h hv.1 hi)
  have h₂ := hv.2.match_rows (fun v => half c (long z P) b l t y m (place r (!b) v))
    (outside z b l t y m) (fun _ hu _ ho => outside_eq h hw hv.1 hl hu ho)
  exact congrArg₂ (· * ·) (congrArg List.prod h₁) (congrArg List.prod h₂)

structure Plate where
  left : List Pin
  right : List Pin
  white : Sheet
  black : Sheet

def Plate.Sound (H : Plate) (a : Atlas) : Prop :=
  ∃ M N, Value a false H.left H.white M ∧ Value a true H.right H.black N

def flips (L : List Pin) (b : Bool) (x y : ℕ) :=
  L.filter fun i => (x.testBit i.val ^^ ((!b) && y.testBit i.val))

def Active (H : Plate) (x y : ℕ) : Prop :=
  ∀ i : Pin, i ∉ H.left → i ∉ H.right →
    x.testBit i.val = false ∧ y.testBit i.val = false

instance (H : Plate) (x y : ℕ) : Decidable (Active H x y) := by unfold Active; infer_instance

def corr (z : ℕ → ℕ) (H : Plate) (x y : ℕ) : ℂ :=
  let l := flips H.left false x y
  let t := flips H.right true x y
  compact z false H.left H.white l t y * compact z true H.right H.black t l y

variable {H : Plate} {x : ℕ}

theorem flips_sub (L : List Pin) (b : Bool) (x y : ℕ) : flips L b x y ⊆ L :=
  fun _ hi => (List.mem_filter.mp hi).1

theorem flips_ok (h : Laid a c r) (hs : H.Sound a) (ha : Active H x y) :
    let l := flips H.left false x y
    let t := flips H.right true x y
    Tint c l false ∧ Tint c t true ∧ (l++t).Nodup ∧ Flipped c x y (l++t) := by
  obtain ⟨M,N,h₁,h₂⟩ := hs
  have hl := h.tint h₁.1 (List.Subset.refl _)
  have hr := h.tint h₂.1 (List.Subset.refl _)
  refine ⟨h.tint h₁.1 (flips_sub ..),h.tint h₂.1 (flips_sub ..),?_,?_⟩
  · refine List.nodup_append.mpr ⟨h₁.1.1.filter _,h₂.1.1.filter _,?_⟩
    rintro i hi j hj rfl
    have he := (hl i (flips_sub _ _ _ _ hi)).symm.trans (hr i (flips_sub _ _ _ _ hj))
    contradiction
  intro i
  by_cases hi : i ∈ H.left
  · have hn : i ∉ H.right := fun hu => Bool.false_ne_true ((hl i hi).symm.trans (hr i hu))
    simp [flips,hi,hn,hl i hi]
  by_cases hj : i ∈ H.right
  · simp [flips,hi,hj,hr i hj]
  simp [flips,hi,hj,(ha i hi hj).1,(ha i hi hj).2]

theorem in_chart (h : Laid a c r) (hs : H.Sound a) (hw : Large P 16) (hz : z 8 = 0)
    (ha : Active H x y) {u : ℝ} {A : Op P} (hm : Masked c x y u A) :
    avg (trial (envelope (long z P))) A = u * (corr z H x y).re := by
  obtain ⟨hl,ht,hd,hf⟩ := flips_ok h hs ha
  obtain ⟨M,N,h₁,h₂⟩ := hs
  rw [hm.parts (long_symm z hw hz) hl ht hd hf,
    compact_eq h hw hz h₁ (flips_sub ..),compact_eq h hw hz h₂ (flips_sub ..),corr]

end Bilayer.Range
