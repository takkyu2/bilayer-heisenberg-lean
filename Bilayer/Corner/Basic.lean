module

public import Bilayer.Spin.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Moving a colour across the diagonal of a square -/

theorem slice_metric (h : f ≠ k) {a : Color} (ha : a ∈ colors) :
    slice f a (metric f k) = (pol a:ℂ) • tile k a := by
  rw [metric,map_sum,sum_eq_single_of_mem a ha]
  · rw [map_smul,slice_tile f a (mem_colors.mp ha) (clear_tile h a),ite_eq_left rfl]
  intro b hb he
  rw [map_smul,slice_tile f a (mem_colors.mp hb) (clear_tile h b),ite_eq_right he,smul_zero]

theorem bridge (h : i ≠ f) (h' : f ≠ k) (hi : Filled i x) (hf : Clear f x)
    (hk : Clear k x) (hik : i ≠ k) :
    tracePair i f (metric f k * x) = pull (Equiv.swap i k) x := by
  rw [mul_comm,trace_prod h hf ((lies_metric f k).clear (by simp [h,hik])),trade_frame hik hi hk,
    Cluster.frame]
  refine sum_congr rfl fun a ha => ?_
  rw [slice_metric h' ha,mul_smul_comm,smul_smul,sq_pol,one_smul,mul_comm]

theorem remap (hik : i ≠ k) (hij : i ≠ j) (hjk : j ≠ k) :
    pull (Equiv.swap i k) (metric i j) = metric j k := by
  rw [metric,metric_swap,metric,map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [map_smul,pull_mul,trade_tile hik,pull_clear hik (clear_tile hij a) (clear_tile hjk.symm a)]

theorem restore (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hx : Lies M x) (hk : k ∉ M) :
    metric j k * tracePair i j x = pull (Equiv.swap i k) (metric i j * tracePair i j x) := by
  rw [pull_mul,remap hik hij hjk,pull_clear hik ((lies_trace hx i j).clear (by simp))
    ((lies_trace hx i j).clear (by simp [hk]))]

end Bilayer.Triplet.Cluster.Corner
