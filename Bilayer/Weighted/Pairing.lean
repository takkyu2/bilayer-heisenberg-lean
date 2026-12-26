module

public import Bilayer.Weighted.Matched

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Bilinear maps on lists, preserving every ordered pair -/

def couple (f : Item → Item → Item) (X Y : Plan) : Plan :=
  X.flatMap fun a => Y.map (f a)

theorem couple_paid {f : Item → Item → Item}
    (h : ∀ a ∈ X, ∀ b ∈ Y, (f a b).Paid s n z t) : Paid s n z t (couple f X Y) := by
  intro e he
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact h a ha b hb

theorem couple_eval (f : Item → Item → Item)
    (L : Op (Rung n))
    (h : ∀ a ∈ X, ∀ b ∈ Y,
      (f a b).eval n z t = L (a.eval n z t * b.eval n z t)) :
    interpret n z t (couple f X Y) = L (interpret n z t X * interpret n z t Y) := by
  have e (a : Item) (ha : a ∈ X) :
      interpret n z t (Y.map (f a)) = L (a.eval n z t * interpret n z t Y) := by
    have aux := h a ha
    clear h
    induction Y with
    | nil => simp
    | cons b Y ih =>
      rw [List.map_cons,calc_cons',calc_cons',mul_add,map_add,aux b List.mem_cons_self]
      exact congrArg (_ + ·) (ih fun b hb => aux b (List.mem_cons_of_mem _ hb))
  clear h
  induction X with
  | nil => simp [couple]
  | cons a X ih =>
    rw [couple,List.flatMap_cons,← couple,calc_join,e a List.mem_cons_self,
      calc_cons',add_mul,map_add]
    exact congrArg (_ + ·) (ih fun a ha => e a (List.mem_cons_of_mem _ ha))

theorem eval_erased (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) :
    interpret n z t (couple erase X Y) =
      trace z 0 (ex n) (interpret n z t X * interpret n z t Y) :=
  couple_eval _ _ fun _ hi _ hj => eval_erase hc hz t (hx _ hi) (hy _ hj)

def recoilOp (z : ℝ) (n : ℕ) : Op (Rung n) :=
  shift 0 (ex n) - (LinearMap.mul ℂ (BellVec n) (cord z 0 (ex n))).comp (trace z 0 (ex n))

theorem eval_scattered (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) :
    interpret n z t (couple scatter X Y) =
      shift 0 (ex n) (interpret n z t X * interpret n z t Y) -
        cord z 0 (ex n) * trace z 0 (ex n) (interpret n z t X * interpret n z t Y) :=
  couple_eval (z:=z) (t:=t) scatter (recoilOp z n) fun _ hi _ hj => eval_scatter hc hz t (hx _ hi) (hy _ hj)

theorem paid_matched (hc : c.Fits n) (hr : Domain s z t)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y)
    (hu : Paid s n z t X) (hv : Paid s n z t Y) :
    Paid s n z t (couple erase X Y) ∧ Paid s n z t (couple scatter X Y) :=
  ⟨couple_paid (fun a hi b hj => (matched hc hr (hx a hi) (hy b hj) (hu a hi) (hv b hj)).1),
   couple_paid (fun a hi b hj => (matched hc hr (hx a hi) (hy b hj) (hu a hi) (hv b hj)).2)⟩

end Bilayer.Triplet.Cluster.Diagram.Weighted
