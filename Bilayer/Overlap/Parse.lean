module

public import Bilayer.Overlap.Term

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

/-! # Rearrange the arms of a two-pair diagram -/

def pick (i j k l : ℕ) (x : ℤ) : Term :=
  if j ≤ k then .four ⟨i,j,k,l⟩ x 0 0 else
    if j ≤ l then .four ⟨i,k,j,l⟩ 0 x 0 else .four ⟨i,k,l,j⟩ 0 0 x

def parse : Row → Term
  | (x, [(i,j),(k,l)]) => pick i j k l x
  | e => .one e

theorem pair_val (i j k l : ℕ) (x : ℤ) :
    (x:ℂ) • localVal n z [(i,j),(k,l)] =
    (z:ℂ)^4 • ((x:ℂ) • two (atPt n i) (atPt n j) (atPt n k) (atPt n l)) := by
  change (x:ℂ) • (cord z (atPt n i) (atPt n j) * (cord z (atPt n k) (atPt n l) * 1)) = _
  simp only [two,cord,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  ring

theorem pick_eval (i j k l : ℕ) (x : ℤ) :
    Term.eval n z (pick i j k l x) = (x:ℂ) • localVal n z [(i,j),(k,l)] := by
  rw [pair_val,pick]
  split
  · simp [Term.eval,joined]
  split <;> simp [Term.eval,joined]

theorem parse_eval (r : Row) : Term.eval n z (parse r) = (r.1:ℂ) • localVal n z r.2 := by
  rcases r with ⟨x,_|⟨⟨i,j⟩,_|⟨⟨k,l⟩,_|_⟩⟩⟩
  · rfl
  · rfl
  · exact pick_eval i j k l x
  · rfl

end Bilayer.Triplet.Cluster.Diagram.Overlap
