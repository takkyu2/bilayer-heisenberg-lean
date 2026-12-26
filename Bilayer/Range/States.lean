module

public import Bilayer.Range.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Finite expansions in the spins on the cut -/

def states : List Pin → List ℕ
  | [] => [0]
  | j::t =>
    let s := states t
    s ++ s.map (fun m => m ^^^ bit j)

theorem states_out (l : List Pin) (m : ℕ) (hm : m ∈ states l) (i : Pin) (hi : i ∉ l) :
    m.testBit i.val = false := by
  induction l generalizing m with
  | nil => simp [states] at hm; simp [hm]
  | cons j t ih =>
    simp at hi
    simp only [states,List.mem_append,List.mem_map] at hm
    rcases hm with h | ⟨m,h,rfl⟩
    · exact ih m h hi.2
    simp [Nat.testBit_xor,bit_test,Ne.symm hi.1,ih m h hi.2]

def Agrees (l : List Pin) (v : Pin → Bool) (m : ℕ) : Prop :=
  ∀ i ∈ l, m.testBit i.val = v i

theorem states_sum (l : List Pin) (v : Pin → Bool) (hl : l.Nodup) :
    ((states l).map fun m => if Agrees l v m then (1 : ℂ) else 0).sum = 1 := by
  induction l with
  | nil => simp [states,Agrees]
  | cons j t ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    have ha (m : ℕ) (hm : m ∈ states t) (s : Bool) :
        Agrees (j::t) v (if s then m ^^^ bit j else m) ↔ s = v j ∧ Agrees t v m := by
      unfold Agrees
      rw [List.forall_mem_cons]
      have e (i : Pin) (hi : i ∈ t) :
          (if s then m ^^^ bit j else m).testBit i.val = m.testBit i.val := by
        have h : j ≠ i := fun h => hj (h.symm ▸ hi)
        cases s <;> simp [Nat.testBit_xor,bit_test,h]
      refine and_congr ?_ (forall_congr' fun i => forall_congr' fun hi => by rw [e i hi])
      cases s <;> simp [Nat.testBit_xor,bit_test,states_out t m hm j hj]
    rw [states,List.map_append,List.sum_append,List.map_map,← ih ht]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    refine List.map_congr_left fun m hm => ?_
    have h₀ : Agrees (j::t) v m ↔ false = v j ∧ Agrees t v m := ha m hm false
    have h₁ : Agrees (j::t) v (m ^^^ bit j) ↔ true = v j ∧ Agrees t v m := ha m hm true
    cases e : v j <;> simp [h₀,h₁,e,ih ht]

end Bilayer.Range
