module

public import Bilayer.Marker.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

def tariff (z u a b c : ℝ) :=
  817/1000*a+((b*a+c+b+a)*(1/(6*q z)*b)+Spin.factor u*b) +
    (dropPair z a b c+b*dropPair z a b c)

theorem tariff_eq (z u a b c : ℝ) :
    Spin.openRate z u a b c (dropPair z a b c) =
      1/2 + tariff z u a b c + 1/(6*q z)*b := by
  unfold Spin.openRate loadPair tariff
  ring

set_option maxHeartbeats 650000 in
theorem growth_change (hz : 0 < z) (h : i ≠ j) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hx : x 0 = 1) (hx' : x' 0 = 1)
    (hs : Change (single i j x) (single i j x') a a')
    (ht : Change (single j i x) (single j i x') b b')
    (hp : Change (both z u i j x) (both z u i j x') c c')
    (h₀ : Isotropic (single i j x)) (h₁ : Isotropic (single i j x'))
    (h₂ : Isotropic (single j i x)) (h₃ : Isotropic (single j i x'))
    (hi : Filled i v) (hj : Clear j v) :
    Change (remnant z u i j x v) (remnant z u i j x' v)
      (tariff z u a b c * total v) (tariff z u a' b' c' * total v) := by
  have hP : EndPiece j i (single j i x) := ⟨single_filled ..,single_clear ..,h₂⟩
  have hQ : EndPiece j i (single j i x') := ⟨single_filled ..,single_clear ..,h₃⟩
  have hb := Change.balanced hz h hs ht hp h₀ h₁
  have he := (hs.moving hz h ⟨single_filled ..,single_clear ..,h₀⟩
    ⟨single_filled ..,single_clear ..,h₁⟩ hi hj).neg
  have ha := ht.matched (Change.same v) hz h.symm hP hQ hj hj hi hi
  have hc := (ht.mul hs |>.sub hp |>.sub ht |>.sub hs |>.mul ha).add
    (ht.scatter hu hu' h.symm hP hQ hj hi)
  have H := hb.mul (Change.same v)
  have hf := (he.add hc).sub (H.sub (ht.mul H))
  rw [pieces hz h hx u hi hj,pieces hz h hx' u hi hj]
  dsimp only
  unfold tariff
  simp only [add_mul,mul_assoc] at hf ⊢
  exact hf

end Bilayer.Triplet.Cluster.Marker
