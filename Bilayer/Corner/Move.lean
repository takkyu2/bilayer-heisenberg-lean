module

public import Bilayer.Corner.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # The two terms which cross the same diagonal -/

/-- Linear part taken out of the local inverse on the occupied bond. -/
def innerPart (z : ℝ) (i j : R) (d x : Poly R) :=
  d * away i (pairOp z i j x)

/-- Part taken out of the annihilation on the open bond. -/
def outerPart (z : ℝ) (i f : R) (d x : Poly R) :=
  -away f (pairOp z f i (d * x))

theorem inner_move (hz : 0 < z) (hij : i ≠ j) (hjk : j ≠ k)
    (hi : Filled i x) (hj : Filled j x) :
    innerPart z i j (deposit z u j k) x =
      ((u/8:ℝ):ℂ) • (metric j k * tracePair i j x) := by
  rw [innerPart,pair_return hz hij hi hj,deposit,seed_metric hz hjk,
    smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  push_cast
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  field_simp
  ring

theorem outer_move (hz : 0 < z) (hif : i ≠ f) (hfk : f ≠ k) (hik : i ≠ k)
    (hi : Filled i x) (hf : Clear f x) (hk : Clear k x) :
    outerPart z i f (deposit z u f k) x =
      -(((u/8:ℝ):ℂ) • pull (Equiv.swap i k) x) := by
  have h : Filled f (deposit z u f k) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz hfk).1]
  rw [outerPart,pair_return hz hif.symm (h.mul x) (hi.mul_right _),trace_swap,
    deposit,seed_metric hz hfk,smul_smul,smul_mul_assoc,map_smul,bridge hif hfk hi hf hk hik,
    smul_smul]
  congr 2
  push_cast
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  field_simp
  ring

theorem across (hz : 0 < z) (hu : 0 ≤ u) (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M)
    (hf : f ∉ M) (hk : k ∉ M) (hij : i ≠ j) (hfk : f ≠ k) :
    total (innerPart z i j (deposit z u j k) x + outerPart z i f (deposit z u f k) x) ≤
      (u/8) * (total x + Real.sqrt 3 / 3 * total (tracePair i j x)) := by
  have hjk : j ≠ k := ne_of_mem_of_not_mem hj hk
  have hik : i ≠ k := ne_of_mem_of_not_mem hi hk
  rw [inner_move hz hij hjk (hx.filled hi) (hx.filled hj),
    outer_move hz (ne_of_mem_of_not_mem hi hf) hfk hik (hx.filled hi) (hx.clear hf) (hx.clear hk),
    restore hij hik hjk hx hk,← sub_eq_add_neg,← smul_sub,← map_sub,
    total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Cluster.total_pull,
    ← neg_sub,total_neg]
  exact mul_le_mul_of_nonneg_left (diagonal hij hx hi hj) (by positivity)

end Bilayer.Triplet.Cluster.Corner
