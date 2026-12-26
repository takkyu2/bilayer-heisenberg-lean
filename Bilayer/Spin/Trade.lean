module

public import Bilayer.Spin.Endpoints

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # The exchange has the same expectation as the trace projection on disjoint products -/

theorem trade_value (h : i ≠ j) (hm : Lies M x) (hn : Lies D y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Filled i y) (hj' : Clear j y)
    (hx : Isotropic x) (hd : Disjoint (M.erase i) (D.erase i)) :
    (form (x * pull (Equiv.swap i j) y) (y * pull (Equiv.swap i j) x)).re =
       (amp x ^ 2 / 3) * amp y ^ 2 := by
  rw [form_trade h hi hj hi' hj',Complex.re_sum,← amp_slices hi',mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_eq_single_of_mem a ha]
  · rw [mul_comm (slice i a y),← amp_sq_eq,amp_mul (lies_slice hm i a) (lies_slice hn i a) hd,
      mul_pow,amp_slice hx.1 hi (mem_colors.mp ha)]
  intro b hb he
  rw [mul_comm (slice i a y),form_mul (lies_slice hm i _) (lies_slice hn i _)
    (lies_slice hm i _) (lies_slice hn i _) hd,
    form_slice_zero hx.2 (mem_colors.mp ha) (mem_colors.mp hb) (Ne.symm he),zero_mul]

omit [Fintype R] in
theorem swap_twice (i j : R) (y : Poly R) :
    pull (Equiv.swap i j) (pull (Equiv.swap i j) y) = y := by
  ext k
  rw [pull_apply,pull_apply]
  congr 1
  funext r
  simp [key_at]

theorem trade_product (h : i ≠ j) (hm : Lies M x) (hn : Lies D y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : Isotropic x) (hd : Disjoint M D) :
    (form (pull (Equiv.swap i j) (x*y)) (x*y)).re = amp (x*y)^2/3 := by
  have hF : Filled i (pull (Equiv.swap i j) y) := by
    have he := pull_hit (Equiv.swap i j) j y
    rw [hj',Equiv.swap_apply_right] at he
    exact he.symm
  have hC : Clear j (pull (Equiv.swap i j) y) := by
    have he := pull_hit (Equiv.swap i j) i y
    rw [hi',Equiv.swap_apply_left,map_zero] at he
    exact he.symm
  have hp := lies_trade h.symm hn hj' hi'
  rw [Equiv.swap_comm j i] at hp
  have hd' : Disjoint (M.erase i) ((insert i (D.erase j)).erase i) := by
    refine hd.mono (erase_subset i M) ?_
    intro a ha
    exact (mem_erase.mp ((mem_insert.mp (mem_erase.mp ha).2).resolve_left (mem_erase.mp ha).1)).2
  have he := trade_value h hm hp hi hj hF hC hx hd'
  rw [swap_twice,amp_pull] at he
  rw [form_comm,Complex.conj_re,pull_mul,mul_comm (pull _ x),he,amp_mul hm hn hd]
  ring

theorem scatt_centered (h : i ≠ j) (hm : Lies M x) (hn : Lies D y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : Isotropic x) (hd : Disjoint M D) :
    (form (scatt i j (x*y)) (x*y)).re = 0 := by
  rw [scatt_apply,form_sub_left,Complex.sub_re,trade_product h hm hn hi hj hi' hj' hx hd,
    form_trace,← amp_sq_eq,amp_trace_prod_sq h hm hn hd hi hj hi' hj' hx.2 hx.1,
    amp_mul hm hn hd,mul_pow,sub_self]

end Bilayer.Triplet.Cluster.Spin
