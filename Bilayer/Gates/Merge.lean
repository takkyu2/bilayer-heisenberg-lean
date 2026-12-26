module

public import Bilayer.Gates.Hop

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

variable {P : Poly R → Prop} {i j₀ : R} {a₁ a₂ : Ticket} {l r : List Ticket}

def ClosedUnder (P : Poly R → Prop) := ∀ {x y}, P x → P y → P (x+y)

theorem closed_source (i j : R) : ClosedUnder (source i j) := by
  rintro a b ⟨ha,hb,he,hf⟩ ⟨ka,kb,ke,kf⟩
  refine ⟨ha.add ka, ?_, ?_, ?_⟩
  · rw [Clear,map_add,show hit j a = 0 from hb,show hit j b = 0 from kb,zero_add]
  · rw [map_add,he,ke]
  intro k
  rw [map_add,hf,kf]

def combine (a : Ticket) : List Ticket → List Ticket
  | [] => [a]
  | b :: bs => if a.1 == b.1 then (a.1,a.2+b.2) :: bs else b :: combine a bs

theorem Covered.join (ha : Covered α a₁ x) (hb : Covered α a₂ y)
    (he : a₁.1 = a₂.1) : Covered α (a₁.1,a₁.2+a₂.2) (x+y) :=
  ⟨fun k hk => (ha.1 k hk).add (hb.1 k (he ▸ hk)),
   (total_add _ _).trans ((add_le_add ha.2 hb.2).trans_eq (cash_add ..).symm)⟩

theorem Rates.combine (hp : ClosedUnder P) (ha : Covered α a₁ x) (hu : P x)
    (hy : Rates α P l y) : Rates α P (Gates.combine a₁ l) (x+y) := by
  induction hy with
  | nil => simp only [Gates.combine, add_zero]; exact .one ha hu
  | cons hb hv hl ih =>
    rw [Gates.combine]
    split
    next h =>
      rw [← add_assoc]
      exact .cons (ha.join hb (eq_of_beq h)) (hp hu hv) hl
    next =>
      rw [add_left_comm]
      exact .cons hb hv ih

def collect (l : List Ticket) := l.foldr combine []

theorem Rates.collect (hp : ClosedUnder P) (hx : Rates α P l x) :
    Rates α P (Gates.collect l) x := by
  induction hx with
  | nil => exact .nil
  | cons ha hu hl ih =>
    exact Rates.combine hp ha hu ih

theorem combine_sub {a b : Ticket} (h : b ∈ combine a l) : ∃ u ∈ (a::l), b.1 = u.1 := by
  induction l with
  | nil => simp only [combine,List.mem_singleton] at h; exact ⟨a,by simp,h ▸ rfl⟩
  | cons c l ih =>
    rw [combine] at h
    split at h
    · rcases List.mem_cons.mp h with h|h
      · exact ⟨a,by simp,by rw [h]⟩
      exact ⟨b,by simp [h],rfl⟩
    · rcases List.mem_cons.mp h with h|h
      · exact ⟨c,by simp,by rw [h]⟩
      obtain ⟨u,hu,he⟩ := ih h
      exact ⟨u,by simp at hu ⊢; tauto,he⟩

theorem collect_sub {b : Ticket} (h : b ∈ collect l) : ∃ u ∈ l, b.1 = u.1 := by
  induction l generalizing b with
  | nil => simp [collect] at h
  | cons a l ih =>
    change b ∈ combine a (collect l) at h
    obtain ⟨u,hu,he⟩ := combine_sub h
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨_,List.mem_cons_self,he⟩
    obtain ⟨v,hv,hf⟩ := ih hu
    exact ⟨v,List.mem_cons_of_mem _ hv,he.trans hf⟩

end Bilayer.Triplet.Cluster.Diagram.Gates
