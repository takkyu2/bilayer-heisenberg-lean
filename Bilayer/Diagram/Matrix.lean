module

public import Bilayer.Diagram.Cord

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A polynomial for twice the conjugated vacuum column at one edge -/

variable {R : Type} [Fintype R] [DecidableEq R]
variable {z : ℝ} {i j : R} {x y w C : Poly R}

def shift (i j : R) := pull (Equiv.swap i j)

def twice (z : ℝ) (i j : R) (x y w : Poly R) :=
  -cord z i j - shift i j x - shift i j y +
    shift i j (w+x*y) + x * shift i j x + y * shift i j y -
    (1+cord z i j-x-y-w+x*y) * trace z i j (w+x*y)

theorem filled_shift (i j : R) (hi : Filled i x) : Filled j (shift i j x) := by
  have e := pull_hit (Equiv.swap i j) i x
  rw [show hit i x = x from hi,Equiv.swap_apply_left] at e
  exact e.symm

theorem filled_shift' (i j : R) (hj : Filled j x) : Filled i (shift i j x) := by
  rw [shift,Equiv.swap_comm]
  exact filled_shift j i hj

theorem double_exchange (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    (2:ℂ) • pairOp z i j x =
      shift i j x - cord z i j * trace z i j x - trace z i j x := by
  have hn : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [pair_scatter hz h hi hj,scatt_apply,smul_sub,smul_smul,smul_smul,
    show (2:ℂ)*(1/2)=1 by norm_num,one_smul,
    show (2:ℂ)*(1/(2*(z:ℂ)^2))=1/(z:ℂ)^2 by ring,
    cord,trace,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,smul_smul,one_div,
    mul_inv_cancel₀ (pow_ne_zero _ hn),one_smul]
  rfl

theorem formula (hz : 0 < z) (h : i ≠ j)
    (hx : x = away j (hit i C)) (hy : y = away i (hit j C)) (hw : w = hit j (hit i C)) :
    (2:ℂ) • dressed (pairOp z i j) (jet i j C) 1 = twice z i j x y w := by
  have ha : Filled i x := hx.symm ▸ (filled_hit i C).away' j
  have hb : Filled j y := hy.symm ▸ (filled_hit j C).away' i
  have hc : Filled i w := hw.symm ▸ (filled_hit i C).hit' j
  have hd : Filled j w := hw.symm ▸ filled_hit j _
  have hi : hit i C = x+w := by rw [hx,hw,away_eq,sub_add_cancel]
  have e₁ : jet i j C = 1 + x + y + (w+x*y) := by
    rw [jet,hi,← hy]
    linear_combination hd.mul_zero hb
  have e₂ : jet i j (-C) = 1 - x - y - w + x*y := by
    rw [jet,map_neg,map_neg,map_neg,hi,← hy]
    linear_combination hd.mul_zero hb
  have e₃ : (2:ℂ) • pairOp z i j 1 = -cord z i j := by
    rw [cord_seed hz h,seed,neg_smul,neg_neg]
  have e₄ : (2:ℂ) • pairOp z i j x = -shift i j x := by
    rw [pair_move hz h ha (hx.symm ▸ clear_away j _),LinearMap.smul_apply,smul_smul,
      show (2:ℂ)*(-1/2) = -1 by norm_num,neg_one_smul]; rfl
  have e₅ : (2:ℂ) • pairOp z i j y = -shift i j y := by
    rw [pair_swap h,pair_move hz h.symm hb (hy.symm ▸ clear_away i _),LinearMap.smul_apply,
      smul_smul,show (2:ℂ)*(-1/2) = -1 by norm_num,neg_one_smul,Equiv.swap_comm]; rfl
  have hs := filled_shift i j ha
  have ht := filled_shift' i j hb
  have hu := filled_shift i j (hc.add (ha.mul y))
  have hv := filled_shift' i j (hd.add (hb.mul_right x))
  have hf := cord_left i j z
  have hg := cord_right i j z
  rw [dressed_one,reciprocal_jet,e₂,e₁,← mul_smul_comm,map_add,map_add,map_add,
    smul_add,smul_add,smul_add,e₃,e₄,e₅,
    double_exchange hz h (hc.add (ha.mul y)) (hd.add (hb.mul_right x)),twice]
  simp only [sub_mul,add_mul,one_mul,mul_add,mul_sub,mul_neg,mul_assoc,
    ha.mul_zero hf,hb.mul_zero hg,hc.mul_zero hf,ha.mul_zero ht,hb.mul_zero hs,
    hd.mul_zero hs,hc.mul_zero ht,ha.mul_zero hv,hb.mul_zero hu,hc.mul_zero hv,mul_zero,
    ha.mul_zero (hf.mul _),hb.mul_zero (hg.mul _),hc.mul_zero (hf.mul _),
    ha.mul_zero (ht.mul_right y)]
  ring

end Bilayer.Triplet.Cluster.Diagram
