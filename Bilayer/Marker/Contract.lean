module

public import Bilayer.Marker.Delta

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

def EndPiece (i j : R) (x : Poly R) : Prop :=
  Filled i x ∧ Clear j x ∧ Isotropic x

theorem EndPiece.sub (hx : EndPiece i j x) (hy : EndPiece i j y) :
    EndPiece i j (x-y) :=
  ⟨hx.1.sub hy.1,by rw [Clear,map_sub,hx.2.1,hy.2.1,sub_self],
   by rw [Isotropic,map_sub,hx.2.2.1,hy.2.2.1]; exact ⟨rfl,fun a => by
     rw [map_sub,hx.2.2.2,hy.2.2.2]⟩⟩

def sink (z : ℝ) (i j : R) : Op R := away i ∘ₗ pairOp z i j

theorem Change.transmit (hx : Change x x' a a') (hz : 0 < z) (h : i ≠ j)
    (hi : Filled i x) (hj : Filled j x) (hi' : Filled i x') (hj' : Filled j x') :
    Change (sink z i j x) (sink z i j x') (1/(2*q z)*a) (1/(2*q z)*a') :=
  hx.map _ (by have := q_pos hz; positivity)
    (pair_double hz h hi hj).2.2.1 (pair_double hz h (hi'.sub hi) (hj'.sub hj)).2.2.1

theorem Change.matched (hx : Change x x' a a') (hy : Change y y' b b') (hz : 0 < z)
    (h : i ≠ j) (hx₀ : EndPiece i j x) (hx₁ : EndPiece i j x')
    (hy₀ : Clear i y) (hy₁ : Clear i y') (hf₀ : Filled j y) (hf₁ : Filled j y') :
    Change (sink z i j (x*y)) (sink z i j (x'*y')) (1/(6*q z)*a*b) (1/(6*q z)*a'*b') := by
  have hq := q_pos hz
  have e : Clear i (y'-y) := by rw [Clear,map_sub,hy₁,hy₀,sub_self]
  have hd := hx₁.sub hx₀
  have h₀ := (match_prod hz h hx₀.1 hx₀.2.1 hx₀.2.2 hy₀ hf₀).1
  have h₁ := (match_prod hz h hd.1 hd.2.1 hd.2.2 hy₁ hf₁).1
  have h₂ := (match_prod hz h hx₀.1 hx₀.2.1 hx₀.2.2 e (hf₁.sub hf₀)).1
  refine ⟨h₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.1 (by positivity)) hy.1
    (total_nonneg _) (mul_nonneg (by positivity) hx.lo)),?_⟩
  rw [← map_sub,show x'*y'-x*y = (x'-x)*y'+x*(y'-y) by ring,map_add]
  refine (total_add ..).trans ((add_le_add
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 (by positivity)) hy.finish
      (total_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hx.le))))
    (h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.1 (by positivity)) hy.2
      (total_nonneg _) (mul_nonneg (by positivity) hx.lo)))).trans_eq ?_)
  ring

end Bilayer.Triplet.Cluster.Marker
