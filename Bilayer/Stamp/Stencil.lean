module

public import Bilayer.Stamp.Send
public import Bilayer.Stamp.Basic
public import Bilayer.Stamp.Valid
public import Bilayer.Overlap.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {p r : ℕ} {X Y Z H : Plan}

/-! # Rooted expansion for the three product terms, the contracted
piece, and the local trace. No translation of the output support. -/

def stencil (p r : ℕ) (v : List (ℕ × ℕ)) (X Y Z H : Plan) : Plan :=
  timesPlan (inject X) (legPlan r) ++
  timesPlan (inject (rotateEnds X)) (legPlan p) ++
  timesPlan (inject (rotateEnds Y)) (legPlan r) ++
  flipSign (timesPlan (inject ([seedItem] ++ correction X Y Z)) (sent r Y)) ++
  timesPlan (inject (H ++ flipSign (reservePlan v) ++ flipSign (timesPlan Y H))) (legPlan p)

theorem stencil_valid (hc : c.Fits n) (hr : Domain s z t)
    (hv : Visible c n r) (p : ℕ) (v : List (ℕ × ℕ))
    (hx : ∀ a ∈ X, usable c (table a.rows)) (hy : ∀ a ∈ Y, usable c (table a.rows))
    (h₁ : Paid s n z t X) (h₂ : Paid s n z t Y) (h₃ : Paid s n z t Z)
    (h₄ : Paid s n z t H) :
    ValidAt s (plot n) z t (stencil p r v X Y Z H) := by
  have a := leg_valid hr n p
  have b := leg_valid hr n r
  have d := up_valid (h₁.turn hc hr.pos hx)
  have e := up_valid (h₂.turn hc hr.pos hy)
  have f : Paid s n z t [seedItem] := by
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact item_paid hr _ _ _
  have w : Paid s n z t (correction X Y Z) :=
    ((h₁.neg.append h₂.neg).append h₃.neg).append (h₁.mul h₂)
  have k := sent_valid hv hr.pos h₂ hy
  have l := up_valid ((h₄.append (reserve_valid hr n v).neg).append (h₂.mul h₄).neg)
  exact (((((up_valid h₁).mul b).append (d.mul a)).append (e.mul b)).append
    ((up_valid (f.append w)).mul k).sub).append (l.mul a)

def Ordered (p r : ℕ) := p = origin ∧ r = right ∨ p = right ∧ r = origin

theorem origin_at (n : ℕ) : atPt n origin = 0 := by rw [atPt,pt_origin,map_zero]
theorem right_at (n : ℕ) : atPt n right = ex n := by rw [atPt,pt_right]; rfl

theorem along (h : Ordered p r) (n : ℕ) :
    Diagram.shift (atPt n p) (atPt n r) = Diagram.shift 0 (ex n) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [origin_at,right_at]
  rw [Diagram.shift,Equiv.swap_comm]
  rfl

theorem seed_along (h : Ordered p r) (n : ℕ) (z : ℝ) :
    cord z (atPt n p) (atPt n r) = cord z 0 (ex n) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [origin_at,right_at]
  exact cord_swap _ _ _
end Bilayer.Triplet.Cluster.Stamp
