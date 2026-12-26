module

public import Bilayer.Marker.Pieces

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

theorem balance_eq (hz : 0 < z) (h : i ≠ j) (u : ℝ) (x : Poly R) :
    balance z u i j x =
      sink z i j (both z u i j x) + sink z i j (single i j x*single j i x) := by
  rw [balance,returnPart,double,both,← deposit_down hz u h,map_add,map_add,add_right_comm]
  unfold sink
  rw [LinearMap.comp_apply,LinearMap.comp_apply,map_add,map_add]

theorem filled_both (hz : 0 < z) (h : i ≠ j) (u : ℝ) (x : Poly R) :
    Filled i (both z u i j x) ∧ Filled j (both z u i j x) := by
  obtain ⟨hi,hj⟩ := joint_filled i j x
  obtain ⟨he,hf,_⟩ := seed_bounds hz h
  exact ⟨hi.add (by rw [Filled,deposit,map_smul,he]),
    hj.add (by rw [Filled,deposit,map_smul,hf])⟩

theorem Change.balanced (hz : 0 < z) (h : i ≠ j)
    (hx : Change (single i j x) (single i j x') a a')
    (hy : Change (single j i x) (single j i x') b b')
    (hp : Change (both z u i j x) (both z u i j x') c c')
    (hi : Isotropic (single i j x)) (hi' : Isotropic (single i j x')) :
    Change (balance z u i j x) (balance z u i j x') (dropPair z a b c) (dropPair z a' b' c') := by
  obtain ⟨h₀,h₁⟩ := filled_both hz h u x
  obtain ⟨h₂,h₃⟩ := filled_both hz h u x'
  have e (A B C : ℝ) : dropPair z A B C = 1/(2*q z)*C + 1/(6*q z)*A*B := by
    unfold dropPair; ring
  rw [balance_eq hz h,balance_eq hz h,e,e]
  exact (hp.transmit hz h h₀ h₁ h₂ h₃).add
    (hx.matched hy hz h ⟨single_filled ..,single_clear ..,hi⟩
      ⟨single_filled ..,single_clear ..,hi'⟩
      (single_clear ..) (single_clear ..) (single_filled ..) (single_filled ..))

end Bilayer.Triplet.Cluster.Marker
