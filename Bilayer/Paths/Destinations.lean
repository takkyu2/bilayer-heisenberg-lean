module

public import Bilayer.Paths.Spokes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner Diagram


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # The four axial and four diagonal destinations counted with multiplicity -/

def spread (G : Rung n → BellVec n) :=
  G (wrap n (2,0)) + G (wrap n (-2,0)) + G (wrap n (0,2)) + G (wrap n (0,-2)) +
  (2:ℂ) • (G (wrap n (1,1)) + G (wrap n (-1,-1)) + G (wrap n (-1,1)) + G (wrap n (1,-1)))

theorem corners (hn : 0 < n) (G : Rung n → BellVec n) (hG : G 0 = 0) :
    (∑ i ∈ links (0 : Rung n), ∑ k ∈ links i, G k) = spread G := by
  have e₁ : ex n + ex n = wrap n (2,0) := by rw [ex,← map_add]; rfl
  have e₂ : -ex n - ex n = wrap n (-2,0) := by rw [ex,← map_neg,← map_sub]; rfl
  have e₃ : ey n + ey n = wrap n (0,2) := by rw [ey,← map_add]; rfl
  have e₄ : -ey n - ey n = wrap n (0,-2) := by rw [ey,← map_neg,← map_sub]; rfl
  have d₁ : ex n + ey n = wrap n (1,1) := by rw [ex,ey,← map_add]; rfl
  have d₂ : -ex n - ey n = wrap n (-1,-1) := by rw [ex,ey,← map_neg,← map_sub]; rfl
  have d₃ : -ex n + ey n = wrap n (-1,1) := by rw [ex,ey,← map_neg,← map_add]; rfl
  have d₄ : ex n - ey n = wrap n (1,-1) := by rw [ex,ey,← map_sub]; rfl
  simp only [sum_links hn,Fintype.sum_bool,lattice,Bool.false_eq_true,ite_false,ite_true,zero_add,
    zero_sub,sub_self,neg_add_cancel,hG,e₁,e₂,e₃,e₄,d₁,d₂,d₃,d₄,
    show ey n + ex n = ex n + ey n by abel,
    show -ey n - ex n = -ex n - ey n by abel,
    show ey n - ex n = -ex n + ey n by abel,
    show -ey n + ex n = ex n - ey n by abel,spread,two_smul]
  abel

end Bilayer.Triplet.Cluster.Paths
