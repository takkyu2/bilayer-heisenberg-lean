module

public import Bilayer.Loops.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-! A sorting key is only a hint. Each block is compared again in full. -/

def vector (A : Pairs) := arrange id 18 (ends A)
def tag (e : Row) :=
  ((vector e.2).foldl (fun t a => 4096*t + a) 1 * 2654435761) % 4294967291

def sortedRows (T : Rows) : Rows :=
  (arrange Prod.fst 72 (T.map fun e => (tag e,e))).map Prod.snd

theorem sortedRows_perm (T : Rows) : (sortedRows T).Perm T := by
  unfold sortedRows
  refine (List.Perm.map _ (arrange_perm _ _ _)).trans ?_
  simp [comp_def]

def equal : List ℕ → List ℕ → Bool
  | [], [] => true
  | i::T, j::U => Nat.beq i j && equal T U
  | _, _ => false

theorem equal_ok {A B : Pairs} (h : equal (vector A) (vector B)) :
    (ends A).Perm (ends B) := by
  have ha {l l' : List ℕ} (hh : equal l l') : l = l' := by
    induction l generalizing l' with
    | nil => cases l' <;> simp [equal] at *
    | cons x l ih =>
      cases l' with
      | nil => simp [equal] at hh
      | cons y l' =>
        simp only [equal,Bool.and_eq_true,Nat.beq_eq] at hh
        rw [hh.1,ih hh.2]
  have he := ha h
  unfold vector at he
  refine (arrange_perm id 18 (ends A)).symm.trans ?_
  rw [he]
  exact arrange_perm id 18 (ends B)

def putRow (e : Row) : List Rows → List Rows
  | (k::U)::V => if equal (vector e.2) (vector k.2) then (e::k::U)::V else [e]::(k::U)::V
  | V => [e]::V

def groups (T : Rows) := T.foldr putRow []

theorem putRow_flat (e : Row) (L : List Rows) :
    (putRow e L).flatten = e :: L.flatten := by
  cases L with
  | nil => rfl
  | cons k V =>
    cases k with
    | nil => rfl
    | cons y U => rw [putRow]; split <;> rfl

theorem groups_flat (T : Rows) : (groups T).flatten = T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [groups,List.foldr_cons,putRow_flat,← groups,ih]

def valid : Rows → Prop
  | [] => True
  | e::T => common e.2 T

theorem putRow_valid (e : Row) {L : List Rows} (h : ∀ T ∈ L, valid T) :
    ∀ T ∈ putRow e L, valid T := by
  have he : valid [e] := by simp [valid,common]
  cases L with
  | nil => simpa [putRow] using he
  | cons S L =>
    cases S with
    | nil => simpa only [putRow,List.forall_mem_cons] using And.intro he h
    | cons k U =>
      rw [putRow]
      split
      next hv =>
        have hp : common k.2 U := h _ List.mem_cons_self
        rw [List.forall_mem_cons]
        refine ⟨?_,fun T ht => h _ (List.mem_cons_of_mem _ ht)⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact equal_ok hv
        exact (equal_ok hv).trans (hp _ hy)
      rw [List.forall_mem_cons]
      exact ⟨he,h⟩

theorem groups_valid (T : Rows) : ∀ S ∈ groups T, valid S := by
  induction T with
  | nil => simp [groups]
  | cons e T ih => exact putRow_valid e ih

end Bilayer.Triplet.Cluster.Diagram.Loops
