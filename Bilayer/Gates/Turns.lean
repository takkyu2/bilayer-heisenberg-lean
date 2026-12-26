module

public import Bilayer.Gates.Match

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

variable {L : List ℕ} {p r : Cell}

def circuit (L : List ℕ) (a : Item) : Item :=
  revise (along a) fun s => (price hopBill (tickets s L a) (tickets s L a)+1)/2

abbrev twoTurns (L : List ℕ) := rebill L (fun _ => hopBill) around

def turns (L : List ℕ) : Plan → Plan
  | [] => []
  | a :: X => circuit L a :: (X.map (twoTurns L a) ++ turns L X)

theorem pay_turn (hc : c.Fits n) (hr : Domain s z t) (hd : allowed c L)
    (hd' : Direction p r) (ha : a.Side c p r) (hb : b.Side c p r) :
    (circuit L a).Paid s n z t ∧ (twoTurns L a b).Paid s n z t := by
  have hw : r = 0 ∨ r = east := hd'.elim (fun e => .inr e.2) (fun e => .inl e.2)
  have ha' := pay_side hr hc L ha hw
  have hb' := pay_side hr hc L hb hw
  have hu := skip_both hd hc s a
  unfold circuit twoTurns rebill
  rw [paid_at,paid_at,eval_along hc hr.pos t ha.1,eval_around hc hr.pos t ha.1 hb.1]
  rcases hd' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [map_zero] at ha' hb'
    exact ⟨hop_self hr.pos (east_ne n) hu ha',hop hr.pos (east_ne n) hu ha' hb'⟩
  rw [map_zero] at ha' hb'
  have hu' : skip (wrap n) (ex n) 0 (tickets s L a) :=
    fun _ hi _ hj => (hu _ hi _ hj).symm
  constructor
  · simpa only [shift,Equiv.swap_comm (ex n) 0] using hop_self hr.pos (east_ne n).symm hu' ha'
  simpa only [shift,Equiv.swap_comm (ex n) 0] using hop hr.pos (east_ne n).symm hu' ha' hb'

theorem pay_turns (hc : c.Fits n) (hr : Domain s z t) (hd : allowed c L)
    (hd' : Direction p r) (ha : AtSide c p r V) : Paid s n z t (turns L V) := by
  induction V with
  | nil => intro e he; simp [turns] at he
  | cons a V ih =>
    simp only [AtSide,List.forall_mem_cons] at ha
    rw [turns]
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (pay_turn hc hr hd hd' ha.1 ha.1).1
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (pay_turn hc hr hd hd' ha.1 (ha.2 e he)).2
    exact ih ha.2 b h

theorem same_turns (L : List ℕ) (h : Same V W) : Same (turns L V) (hops W) := by
  induction h with
  | nil => exact .nil
  | @cons j T d e V W h ih =>
    exact .cons ((h.ap (F:=twoTurns L ⟨j,T,d⟩) (G:=around ⟨j,T,e⟩)
      (by intros; exact ⟨rfl,rfl⟩)).append ih)

end Bilayer.Triplet.Cluster.Diagram.Gates
