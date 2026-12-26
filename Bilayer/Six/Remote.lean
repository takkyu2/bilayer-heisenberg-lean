module

public import Bilayer.Six.Pool

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-! Disjoint stencils. A pair of three-site operators cannot contribute
if even its planar projections are more than one step apart. The vertical
step has zero planar length. We retain the original test when it can matter. -/

def coords (r : Arm) := [r.c,r.a,r.b]
def planar (x y : Addr) :=
  (x.1.1 - y.1.1).natAbs + (x.1.2 - y.1.2).natAbs
def regularArm (r : Arm) : Bool :=
  r.a == r.b || r.c != r.a && r.c != r.b

def remote (r s : Arm) : Bool :=
  (coords r).all (fun x => (coords s).all (fun y => decide (1 < planar x y))) &&
    (regularArm r && regularArm s)

def steps := [vertical,east,north,west,south]

theorem one_step (x : Addr) {d : Addr} (hd : d ∈ steps) :
    planar (join x d) x ≤ 1 := by
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;>
    simp [planar,join,vertical,east,west,north,south]

theorem no_switch {r s : Arm} (h : remote r s = true)
    {x d : Addr} (hx : x ∈ coords s) (hd : d ∈ steps) :
    sparseSwitch r s x (join x d) = [] := by
  simp only [remote,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have diff {a b : Addr} (ha : a ∈ coords r) (hb : b ∈ coords s) : a ≠ b := by
    intro he
    have hu := h.1 _ ha _ hb
    simp [he,planar] at hu
  have step {a : Addr} (ha : a ∈ coords r) : a ≠ join x d := by
    rintro rfl
    exact (Nat.not_lt.mpr (one_step x hd)) (h.1 _ ha x hx)
  have hh : separated r s x (join x d) := by
    change (regularArm r && (regularArm s && _)) = true
    rw [h.2.1,h.2.2]
    simp only [Bool.and_eq_true,bne_iff_ne,true_and]
    repeat' apply And.intro
    all_goals first
      | exact step (by simp [coords])
      | exact diff (by simp [coords]) hx
      | exact diff (by simp [coords]) (by simp [coords])
  simp only [sparseSwitch,hh,↓reduceIte]

theorem empty_fan (x : Addr) (K : Addr → Lin)
    (h : ∀ d ∈ steps, K (join x d) = []) : fanRow x K = [] := by
  simp only [fanRow,h vertical (by simp [steps]),h east (by simp [steps]),
    h north (by simp [steps]),h west (by simp [steps]),h south (by simp [steps])]
  rfl

theorem remote_empty {r s : Arm} (h : remote r s = true) : localRow r s = [] := by
  unfold localRow stencil
  have e₁ := empty_fan s.c (sparseSwitch r s s.c)
    (fun _ hd => no_switch h (by simp [coords]) hd)
  have e₂ := empty_fan s.a
    (fun y => if s.c = s.a ∨ s.c = y then [] else sparseSwitch r s s.a y)
    (fun d hd => by simp only [no_switch h (x:=s.a) (by simp [coords]) hd,ite_self])
  have e₃ := empty_fan s.b
    (fun y => if (s.c = s.b ∨ s.c = y) ∨ (s.a = s.b ∨ s.a = y) then []
      else sparseSwitch r s s.b y)
    (fun d hd => by simp only [no_switch h (x:=s.b) (by simp [coords]) hd,ite_self])
  rw [e₁,e₂,e₃]
  rfl

def nearby (r s : Arm) :=
  if remote r s then [] else Lin.compact (times r (times s (localRow r s)))

theorem nearby_eq (r s : Arm) :
    nearby r s = Lin.compact (times r (times s (localRow r s))) := by
  unfold nearby
  split
  · next h => rw [remote_empty h]; rfl
  rfl

def together (A B : List Arm) :=
  pool 7 (A.map fun r => pool 7 (B.map (nearby r)))

theorem together_eq (A B : List Arm) :
    together A B = summarized A B := by
  have h : nearby = fun r s => Lin.compact (times r (times s (localRow r s))) :=
    funext fun r => funext (nearby_eq r)
  rw [together,h]
  rfl

end Bilayer.Dynamic.Six
