module

public import Bilayer.Marker.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function Diagram

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M : Finset R}
variable {a a' b b' c c' z u : ℝ}

/-- Expose one of two inputs at an extra site. -/
def fork (i : R) (x v : Poly R) :=
  lift x * transfer i v + lift v * transfer i x

theorem fork_total (hz : 0 < z) (hx : Filled i x) (hv : Filled i v)
    (he : Isotropic x) :
    total (fork i x v) ≤ (817/500)*total x*total v := by
  have h : some i ≠ (none : Option R) := by simp
  have hm := joint_hop hz h (lift_filled hx) (clear_lift x) (lift_filled hv)
    (clear_lift v) (lift_iso he)
  rw [pair_move hz h (lift_filled hx) (clear_lift x),
      pair_move hz h (lift_filled hv) (clear_lift v),
      LinearMap.smul_apply,LinearMap.smul_apply,mul_smul_comm,smul_mul_assoc,
      mul_comm _ (lift v),← smul_add,total_smul,norm_div,norm_neg,norm_one,Complex.norm_ofNat,
      total_lift,total_lift] at hm
  unfold fork transfer
  linarith only [hm]

theorem clear_pass (h : i ≠ j) (hj : Clear j v) :
    Clear (some j) (transfer i v) := by
  have ht := pull_hit (Equiv.swap (some i) none) (some j) (lift v)
  rw [lift_clear hj,map_zero,Equiv.swap_apply_of_ne_of_ne (by simpa using h.symm) (by simp)] at ht
  exact ht.symm

theorem fork_clear (h : i ≠ j) (hx : Clear j x) (hv : Clear j v) :
    Clear (some j) (fork i x v) := by
  rw [fork,Clear,map_add,(lift_clear hx).mul (clear_pass h hv),
    (lift_clear hv).mul (clear_pass h hx),add_zero]

theorem fork_filled (hx : Filled i x) (hv : Filled i v) :
    Filled none (fork i x v) :=
  ((transfer_filled hv).mul_right _).add ((transfer_filled hx).mul_right _)

theorem pass_trace (h : i ≠ j) (hv : Filled i v) (hv' : Clear j v) (hy : Clear i y) :
    tracePair none (some j) (transfer i v * lift y) = lift (tracePair i j (v*y)) := by
  rw [trace_prod (by simp) (clear_pass h hv') (clear_lift _),trace_prod h hv' hy,map_sum]
  exact sum_congr rfl fun a ha => by rw [slice_transfer hv ha,map_smul,lift_mul,lift_slice j]

theorem sink_trace (hz : 0 < z) (h : i ≠ j) (hx : Filled i x) (hy : Filled j x) :
    sink z i j x = (-1/(2*(z:ℂ)^2)) • tracePair i j x :=
  pair_return hz h hx hy

theorem sink_swap (hz : 0 < z) (h : i ≠ j) (hx : Filled i x) (hy : Filled j x) :
    sink z i j x = sink z j i x := by
  rw [sink_trace hz h hx hy,sink_trace hz h.symm hy hx,trace_swap]

theorem pass_sink (hz : 0 < z) (h : i ≠ j)
    (hx : Clear j x) (hv : Filled i v) (hv' : Clear j v) (hy : Clear i y) (hy' : Filled j y) :
    sink z none (some j) ((lift x * transfer i v)*lift y) =
      lift (x * sink z i j (v*y)) := by
  have hw := cut_other (clear_lift x) (lift_clear hx) z (transfer i v * lift y)
  simp only [Diagram.trace,LinearMap.smul_apply,mul_smul_comm] at hw
  have hw' := smul_right_injective _ (by exact_mod_cast (by positivity : 1/z^2 ≠ 0) :
    (1:ℂ)/(z:ℂ)^2 ≠ 0) hw
  rw [mul_assoc,sink_trace hz (by simp) (((transfer_filled hv).mul _).mul_right _)
      (((lift_filled hy').mul_right _).mul_right _),hw',pass_trace h hv hv' hy,
      sink_trace hz h (hv.mul _) (hy'.mul_right _),lift_mul,map_smul,mul_smul_comm]

def sym (z : ℝ) (i j : R) (x v y : Poly R) :=
  x*sink z i j (v*y) + v*sink z i j (x*y)

theorem sym_eq (hz : 0 < z) (h : i ≠ j) (hx : Filled i x) (hx' : Clear j x)
    (hv : Filled i v) (hv' : Clear j v) (hy : Clear i y) (hy' : Filled j y) :
    sink z none (some j) (fork i x v * lift y) = lift (sym z i j x v y) := by
  rw [fork,add_mul,map_add,pass_sink hz h hx' hv hv' hy hy',pass_sink hz h hv' hx hx' hy hy',
    sym,map_add]

end Bilayer.Triplet.Cluster.Marker.Exchange
