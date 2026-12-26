module

public import Bilayer.Seventh.Preserve.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

theorem Agree.cross (h : Agree j A B) (g : Agree j C D)
    {f : Item → Item → Item} (hf : ∀ a b, (f a b).deg = a.deg + b.deg) :
    Agree j (couple f A C) (couple f B D) := by
  have hl : Agree j (couple f A C) (couple f B C) := by
    unfold couple
    apply h.flat
    intro a b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    rw [hf]
    omega
  have hr (P : Plan) : Agree j (couple f P C) (couple f P D) := by
    induction P with
    | nil => rfl
    | cons a P ih =>
      exact (g.map (f:=f a) (by intro b; rw [hf]; omega)).append ih
  exact Eq.trans hl (hr B)

theorem Agree.mul (h : Agree j A B) (g : Agree j C D) :
    Agree j (timesPlan A C) (timesPlan B D) :=
  h.cross g (f:=timesItem) (fun _ _ => rfl)

theorem Agree.flip (h : Agree j A B) : Agree j (flipSign A) (flipSign B) :=
  h.map fun _ => le_rfl

theorem Agree.turn (h : Agree j A B) : Agree j (rotateEnds A) (rotateEnds B) :=
  h.map fun _ => le_rfl

theorem Agree.cost (h : Agree j A B) (g : Agree j C D) (p : Agree j X Y) :
    Agree j (correction A C X) (correction B D Y) :=
  ((h.flip.append g.flip).append p.flip).append (h.mul g)

theorem Agree.loss (h : Agree j A B) (g : Agree j C D) (p : Agree j X Y) :
    Agree j (rawLoss A C X) (rawLoss B D Y) :=
  (p.map (f:=cutOne) fun _ => le_rfl).append (h.cross g (f:=erase) fun _ _ => rfl)

end Bilayer.Triplet.Cluster.Diagram.Preserve
