module

public import Bilayer.Cluster.Permutation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Rescaled edge matrix in terms of exchange and contraction -/

variable {z : ℝ} {i j : R} {x y : Poly R} {M N : Finset R} {k : Key R}

theorem seed_metric (hz : 0 < z) (h : i ≠ j) :
    seed z i j = (-(z:ℂ)^2/2) • metric i j := by
  rw [seed,← ket_zero,col_equal hz h (k := 0) rfl]
  conv_rhs => rw [← mul_one (metric i j),← ket_zero,metric_ket h _ rfl rfl,smul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [smul_smul]
  congr 1
  simp [amplitude,factor,pol,show a ≠ 0 from mem_colors.mp ha]; ring

theorem pair_move (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x) :
    pairOp z i j x = ((-1/2:ℂ) • pull (Equiv.swap i j)) x := by
  refine map_basis x fun k hk => ?_
  have hj' := hj.coeff hk
  rw [LinearMap.smul_apply,col_distinct hz h ((hj'.symm) ▸ hi.coeff hk),trade_ket h]
  simp [moveSign,hj',neg_div,one_div]

def scatt (i j : R) : Op R :=
  pull (Equiv.swap i j) - create (metric i j) ∘ₗ tracePair i j

theorem scatt_apply (i j : R) (x : Poly R) :
    scatt i j x = pull (Equiv.swap i j) x - metric i j * tracePair i j x := rfl

theorem col_scatter (hz : 0 < z) (h : i ≠ j) (hi : k i ≠ 0) (hj : k j ≠ 0) :
    pairOp z i j (ket k) =
      (1/2:ℂ) • scatt i j (ket k) - (1/(2*(z:ℂ)^2)) • tracePair i j (ket k) := by
  rw [scatt_apply,trade_ket h,trace_ket h]
  by_cases he : k i = k j
  · let r := writePair k i j 0 0
    have e (a : Color) : writePair r i j a a = writePair k i j a a := by
      funext l
      simp [r,writePair]; split_ifs <;> rfl
    have e' : writePair k i j (k j) (k i) = k := by
      funext l
      by_cases hl : l = i <;> by_cases hl' : l = j <;> simp [writePair,hl,hl',he]
    have heq : writePair k i j (k i) (k i) = k := by
      simpa only [he] using e'
    have H : metric i j * ket (writePair k i j 0 0) =
        (pol (k i) : ℂ) • ket k +
        ∑ a ∈ colors.erase (k i), (pol a:ℂ) • ket (writePair k i j a a) := by
      change metric i j * ket r = _
      rw [metric_ket h r (by simp [r,writePair]) (by simp [r,writePair,h.symm])]
      simp only [e]
      rw [← add_sum_erase _ _ (mem_colors.mpr hi),heq]
    rw [ite_eq_left ⟨he,hi⟩,e',mul_smul_comm,H,smul_add,smul_smul,sq_pol,one_smul,
      sub_add_cancel_left,smul_neg,smul_smul,smul_smul,col_equal hz h he,
      ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hi, mem_univ 0⟩),erase_right_comm]
    rw [sub_eq_add_neg,add_comm (-( _ • _)),← neg_smul,← neg_smul,smul_sum]
    congr 1
    · congr 1
      simp [amplitude,factor,hi,pol]; ring
    refine sum_congr rfl fun a ha => ?_
    rw [smul_smul]
    congr 1
    have ha' : a ≠ 0 := (mem_erase.mp (mem_erase.mp ha).2).1
    have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    simp [amplitude,factor,hi,ha']
    field_simp
  rw [ite_eq_right (fun e => he e.1),mul_zero,sub_zero,smul_zero,sub_zero,col_distinct hz h he]
  simp [moveSign,hi,hj,one_div]

theorem pair_scatter (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    pairOp z i j x = (1/2:ℂ) • scatt i j x - (1/(2*(z:ℂ)^2)) • tracePair i j x := by
  exact map_basis (W := pairOp z i j)
    (U := (1/2:ℂ) • scatt i j - (1/(2*(z:ℂ)^2)) • tracePair i j)
    x fun k hk => col_scatter hz h (hi.coeff hk) (hj.coeff hk)

end Bilayer.Triplet.Cluster
