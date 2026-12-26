module

public import Bilayer.Cluster.Scattering

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # One edge on arbitrary spatial supports

The effective weight q is the square of the rescaling divided by √3. -/

abbrev q (z : ℝ) := z^2 / Real.sqrt 3
theorem q_pos {z : ℝ} (hz : 0 < z) : 0 < q z := by unfold q; positivity

variable {z : ℝ} {i j : R} {x y : Poly R} {M N : Finset R}

theorem seed_total (hz : 0 < z) (h : i ≠ j) : total (seed z i j) = 3/2 * q z := by
  rw [seed_metric hz h,total_smul,norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hz,Complex.norm_ofNat,(lies_metric i j).total,amp_metric h,q]
  have ht : 0 < Real.sqrt 3 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

theorem seed_bounds (hz : 0 < z) (h : i ≠ j) :
    Filled i (seed z i j) ∧ Filled j (seed z i j) ∧ total (seed z i j) ≤ 3/2 * q z :=
  ⟨(Triplet.seed_bounds hz h).1, (Triplet.seed_bounds hz h).2.1, (seed_total hz h).le⟩

theorem pair_singleL (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x) :
    Clear i (pairOp z i j x) ∧ Filled j (pairOp z i j x) ∧
      total (pairOp z i j x) ≤ 1/2 * total x := by
  obtain ⟨ha,hb,_⟩ := Triplet.pair_singleL hz h hi hj
  refine ⟨ha,hb,?_⟩
  rw [pair_move hz h hi hj,LinearMap.smul_apply,total_smul,total_pull]
  norm_num

theorem pair_singleR (hz : 0 < z) (h : i ≠ j) (hi : Clear i x) (hj : Filled j x) :
    Filled i (pairOp z i j x) ∧ Clear j (pairOp z i j x) ∧
      total (pairOp z i j x) ≤ 1/2 * total x := by
  rw [pair_swap h]
  obtain ⟨ha,hb,hc⟩ := pair_singleL hz h.symm hj hi
  exact ⟨hb,ha,hc⟩

theorem total_return (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    total (away i (pairOp z i j x)) = (1/(2*z^2)) * total (tracePair i j x) := by
  rw [pair_return hz h hi hj,total_smul,norm_div,norm_neg,norm_one,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,Complex.norm_ofNat]

theorem total_scatter (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    total (hit i (pairOp z i j x)) = 1/2 * total (scatt i j x) := by
  rw [pair_hit hz h hi hj,total_smul,norm_div,norm_one,Complex.norm_ofNat]

theorem pair_double (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    let v := pairOp z i j x
    Filled j (hit i v) ∧ Clear j (away i v) ∧
      total (away i v) ≤ 1/(2*q z) * total x ∧ total (hit i v) ≤ total x := by
  obtain ⟨ha,hb,_⟩ := Triplet.pair_double hz h hi hj
  refine ⟨ha,hb,?_,?_⟩
  · rw [total_return hz h hi hj]
    have he : total (tracePair i j x) ≤ Real.sqrt 3 * total x := by
      refine total_columns _ _ fun M => ?_
      rw [(lies_trace (lies_slab M x) i j).total,(lies_slab M x).total]
      exact amp_trace h _
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(2*z^2))).trans_eq
      (by unfold q; field_simp)
  rw [total_scatter hz h hi hj]
  have he : total (scatt i j x) ≤ 2 * total x := by
    refine total_columns _ _ fun M => ?_
    rw [(lies_scatt (lies_slab M x) (filled_slab hi M) (filled_slab hj M)).total,(lies_slab M x).total]
    exact amp_scatt h _
  linarith

end Bilayer.Triplet.Cluster
