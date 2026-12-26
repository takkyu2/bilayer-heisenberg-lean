module

public import Bilayer.Marker.Window

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

/-! # Tracking the increase of a polynomial norm -/

def Change (x y : Poly R) (a b : ℝ) : Prop :=
  total x ≤ a ∧ total (y-x) ≤ b-a

theorem Change.start (hx : Change x x' a a') : total x ≤ a := hx.1

theorem Change.finish (hx : Change x x' a a') : total x' ≤ a' := by
  have he := total_add (x'-x) x
  rw [sub_add_cancel] at he
  linarith only [he,hx.1,hx.2]

theorem Change.lo (hx : Change x x' a a') : 0 ≤ a := (total_nonneg _).trans hx.1
theorem Change.hi (hx : Change x x' a a') : 0 ≤ a' := (total_nonneg _).trans hx.finish

theorem Change.le (hx : Change x x' a a') : a ≤ a' :=
  sub_nonneg.mp ((total_nonneg _).trans hx.2)

theorem Change.same (x : Poly R) : Change x x (total x) (total x) := by
  exact ⟨le_rfl, by simp⟩

theorem Change.add (hx : Change x x' a a') (hy : Change y y' b b') :
    Change (x+y) (x'+y') (a+b) (a'+b') := by
  refine ⟨(total_add ..).trans (add_le_add hx.1 hy.1),?_⟩
  rw [add_sub_add_comm,add_sub_add_comm]
  exact (total_add ..).trans (add_le_add hx.2 hy.2)

theorem Change.neg (hx : Change x x' a a') : Change (-x) (-x') a a' := by
  exact ⟨(total_neg _).le.trans hx.1,by rw [show -x' - -x = -(x'-x) by abel, total_neg]; exact hx.2⟩

theorem Change.sub (hx : Change x x' a a') (hy : Change y y' b b') :
    Change (x-y) (x'-y') (a+b) (a'+b') := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Change.mul (hx : Change x x' a a') (hy : Change y y' b b') :
    Change (x*y) (x'*y') (a*b) (a'*b') := by
  refine ⟨(total_mul ..).trans (mul_le_mul hx.1 hy.1 (total_nonneg _) hx.lo),?_⟩
  rw [show x'*y'-x*y = (x'-x)*y'+x*(y'-y) by ring]
  refine (total_add ..).trans ((add_le_add
    ((total_mul ..).trans (mul_le_mul hx.2 hy.finish (total_nonneg _) (sub_nonneg.mpr hx.le)))
    ((total_mul ..).trans (mul_le_mul hx.1 hy.2 (total_nonneg _) hx.lo))).trans_eq ?_)
  ring

theorem Change.map (hx : Change x x' a a') (V : Op R) (hc : 0 ≤ c)
    (h : total (V x) ≤ c*total x) (h' : total (V (x'-x)) ≤ c*total (x'-x)) :
    Change (V x) (V x') (c*a) (c*a') := by
  refine ⟨h.trans (mul_le_mul_of_nonneg_left hx.1 hc),?_⟩
  rw [← map_sub,← mul_sub]
  exact h'.trans (mul_le_mul_of_nonneg_left hx.2 hc)

end Bilayer.Triplet.Cluster.Marker
