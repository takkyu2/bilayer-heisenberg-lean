module

public import Bilayer.Exchange.Mix
public import Bilayer.Marker.Rise

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function Diagram

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M : Finset R}
variable {a a' b b' c c' z u : ℝ}

theorem together (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ)
    (hi : Filled i v) (hj : Clear j v) :
    remnant z u i j x v =
      let X := single i j x
      let Y := single j i x
      let Z := both z u i j x
      let B := sym z i j X v Y + sink z i j Z * v;
      -hops z i j X v + Spin.direct u j i (Y*v) - Z * sink z j i (Y*v) -
        Y * sink z j i (Y*v) - (B - Y*B) := by
  dsimp only
  have he : sink z i j (v*single j i x) = sink z j i (single j i x*v) := by
    rw [sink_swap hz h (hi.mul _) ((single_filled ..).mul_right v),mul_comm]
  rw [pieces hz h hx u hi hj]
  dsimp only
  rw [balance_eq hz h u,sym,he]
  ring

def price (z u a b c : ℝ) :=
  817/1000*a + Spin.factor u*b + c*(1/(6*q z)*b) + ratio z/2*b*b +
    (1+b)*(ratio z*a*b+1/(2*q z)*c)

set_option maxHeartbeats 1500000 in
theorem combined (hz : 0 < z) (h : i ≠ j) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hx : x 0 = 1) (hx' : x' 0 = 1)
    (hs : Change (single i j x) (single i j x') a a')
    (ht : Change (single j i x) (single j i x') b b')
    (hp : Change (both z u i j x) (both z u i j x') c c')
    (h₀ : Isotropic (single i j x)) (h₁ : Isotropic (single i j x'))
    (h₂ : Isotropic (single j i x)) (h₃ : Isotropic (single j i x'))
    (hi : Filled i v) (hj : Clear j v) :
    Change (remnant z u i j x v) (remnant z u i j x' v)
      (price z u a b c * total v) (price z u a' b' c' * total v) := by
  have hX : EndPiece i j (single i j x) := ⟨single_filled ..,single_clear ..,h₀⟩
  have hX' : EndPiece i j (single i j x') := ⟨single_filled ..,single_clear ..,h₁⟩
  have hY : EndPiece j i (single j i x) := ⟨single_filled ..,single_clear ..,h₂⟩
  have hY' : EndPiece j i (single j i x') := ⟨single_filled ..,single_clear ..,h₃⟩
  obtain ⟨hx₁,hx₂⟩ := filled_both hz h u x
  obtain ⟨hy₁,hy₂⟩ := filled_both hz h u x'
  have hb := (cross_change hz h hs ht hX hX' hY hY' hi hj).add
    ((hp.transmit hz h hx₁ hx₂ hy₁ hy₂).mul (Change.same v))
  have he := (hs.moving hz h hX hX' hi hj).neg.add (ht.scatter hu hu' h.symm hY hY' hj hi)
  have ha := ht.matched (Change.same v) hz h.symm hY hY' hj hj hi hi
  have hf := ((he.sub (hp.mul ha)).sub
    (self_change hz h.symm ht hY hY' hi hj)).sub (hb.sub (ht.mul hb))
  rw [together hz h hx u hi hj,together hz h hx' u hi hj]
  dsimp only
  convert hf using 1 <;> unfold price <;> ring

def reduction (z a b : ℝ) := 183/1000/(6*q z) * (b^2 + 2*(1+b)*a*b)

theorem price_eq (z u a b c : ℝ) :
    price z u a b c = tariff z u a b c - reduction z a b := by
  unfold price tariff reduction ratio dropPair
  ring

end Bilayer.Triplet.Cluster.Marker.Exchange
