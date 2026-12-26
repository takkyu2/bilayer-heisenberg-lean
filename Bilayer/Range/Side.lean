module

public import Bilayer.Range.Global

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Two independent sign sums because all nonzero angles join the two colours -/

theorem states_append (l t : List Pin) :
    states (l ++ t) = (states l).flatMap fun m => (states t).map (fun n => m ^^^ n) := by
  induction l with
  | nil => simp [states]
  | cons j l ih =>
    rw [List.cons_append,states,ih,states,List.flatMap_append,List.flatMap_map,
      List.map_flatMap]
    simp only [List.map_map,Function.comp_def,Nat.xor_assoc,Nat.xor_comm (bit j)]

theorem sum_blocks (L T : List ℕ) (f g h : ℕ → ℂ)
    (hh : ∀ i ∈ L, ∀ j ∈ T, h (i ^^^ j) = f i * g j) :
    ((L.flatMap fun i => T.map (fun j => i ^^^ j)).map h).sum =
      (L.map f).sum * (T.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      add_mul,ih (fun j hj => hh j (List.mem_cons_of_mem _ hj)),List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left (hh i (List.mem_cons_self ..))

def Tint (c : Chart P) (l : List Pin) (b : Bool) : Prop := ∀ i ∈ l, (c i).2 = b

variable {G : Network P} {l t : List Pin} {b : Bool} {m m' : ℕ}

theorem Tint.color (hl : Tint c l b) {i : Site P} (hi : i ∈ marked c l) : i.2 = b := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact hl j (List.mem_toFinset.mp hj)

theorem marked_append (c : Chart P) (l t : List Pin) :
    marked c (l++t) = marked c l ∪ marked c t := by
  simp [marked,map_union]

theorem Tint.separate (hl : Tint c l b) (ht : Tint c t (!b)) :
    Disjoint (marked c l) (marked c t) := by
  refine disjoint_left.mpr fun i h₁ h₂ => ?_
  have h := (hl.color h₁).symm.trans (ht.color h₂)
  cases b <;> simp at h

theorem merge_at (hl : Tint c l b) (ht : Tint c t (!b)) (hm : m' ∈ states t)
    {i : Site P} (hi : i ∈ marked c l) :
    assign c (m ^^^ m') i = assign c m i := by
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  have he := hl j (List.mem_toFinset.mp hj)
  have hu : j ∉ t := fun h => by
    have ha := he.symm.trans (ht j h)
    cases b <;> simp at ha
  rw [assign_at,assign_at,Nat.testBit_xor,states_out t m' hm j hu,Bool.xor_false]

theorem field_merge (hs : Symmetric G) (hl : Tint c l b) (ht : Tint c t (!b))
    (hm : m' ∈ states t) {j : Site P} (hj : j.2 ≠ b) (q : Bool) :
    field c G (marked c (l++t)) (m ^^^ m') j q =
      field c G (marked c l) m j q := by
  rw [field,marked_append,prod_union (hl.separate ht),field]
  have he {i} (hi : i ∈ marked c t) : i.2 = j.2 := by
    rw [ht.color hi]
    revert hj; cases b <;> cases j.2 <;> simp
  rw [prod_eq_one (s:=marked c t) (fun i hi => hs.same _ _ (he hi) _),mul_one]
  exact prod_congr rfl fun i hi => by rw [merge_at hl ht hm hi]

end Bilayer.Range
