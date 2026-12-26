module

public import Bilayer.Rotation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # Real quadratic forms of the excitation and of X sources -/

def L (u v : Wave P) := excitation P u *ᵥ v
def prodR (v w : Wave P) : ℝ := (pairing v w).re
def E (u v : Wave P) : ℝ := prodR v (L u v)

theorem prodR_comm (v w : Wave P) : prodR v w = prodR w v := pairing_re _ _

theorem prodR_self (v : Wave P) : prodR v v = mass v := by
  rw [prodR,pairing_self,Complex.ofReal_re]

theorem add_right (x y z : Wave P) : prodR x (y+z) = prodR x y + prodR x z := by
  simp only [prodR,pairing,Pi.add_apply,mul_add,sum_add_distrib,Complex.add_re]

theorem add_left (x y z : Wave P) : prodR (x+y) z = prodR x z + prodR y z := by
  rw [prodR_comm,add_right,prodR_comm z x,prodR_comm z y]

theorem sub_left (x y z : Wave P) : prodR (x-y) z = prodR x z - prodR y z := by
  simp only [prodR,pairing_sub_left,Complex.sub_re]

theorem sub_right (x y z : Wave P) : prodR x (y-z) = prodR x y - prodR x z := by
  simp only [prodR,pairing_sub,Complex.sub_re]

theorem prodR_scale (v w : Wave P) (r : ℝ) : prodR v ((r:ℂ) • w) = r * prodR v w := by
  rw [prodR,pairing_scale,Complex.re_ofReal_mul]; rfl

theorem scale_left (v w : Wave P) (r : ℝ) : prodR ((r:ℂ) • v) w = r * prodR v w := by
  rw [prodR_comm,prodR_scale,prodR_comm]

theorem scale_both (v w : Wave P) (c : ℂ) :
    prodR (c • v) (c • w) = ‖c‖^2 * prodR v w := by
  rw [prodR,pairing_scale_left,pairing_scale, ← mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  rfl

theorem scaleR_mass (v : Wave P) (r : ℝ) : mass ((r:ℂ) • v) = r^2 * mass v := by
  rw [mass_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mass_para (x y : Wave P) : mass (x+y) + mass (x-y) = 2*(mass x + mass y) := by
  simp only [← prodR_self,add_left,add_right,sub_left,sub_right]
  ring

theorem L_symm (u v w : Wave P) : prodR v (L u w) = prodR (L u v) w := by
  rw [prodR,L,pairing_adjoint,(excitation_hermitian P u).eq]; rfl

theorem L_scale (u v : Wave P) (c : ℂ) : L u (c • v) = c • L u v := Matrix.mulVec_smul _ _ _

theorem L_sub (u v w : Wave P) : L u (v-w) = L u v - L u w := Matrix.mulVec_sub _ _ _

theorem L_add (u v w : Wave P) : L u (v+w) = L u v + L u w := Matrix.mulVec_add _ _ _

theorem E_scale (u v : Wave P) (c : ℂ) : E u (c • v) = ‖c‖^2 * E u v := by
  rw [E,L_scale,scale_both]; rfl

theorem E_real (u v : Wave P) (r : ℝ) : E u ((r:ℂ) • v) = r^2 * E u v := by
  rw [E_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem E_para (u v w : Wave P) : E u (v+w) + E u (v-w) = 2*(E u v + E u w) := by
  simp only [E,L_add,L_sub,add_left,add_right,sub_left,sub_right]
  ring

theorem E_turn (u v : Wave P) : E u (turn v) = E u v := by
  simp only [E,prodR,L,turn_excitation,turn_pair]

theorem E_nonneg {u : Wave P} (hu : Ground P u) (v : Wave P) : 0 ≤ E u v := by
  rw [E,prodR,L,excitation_residue]
  exact div_nonneg (ground_bottom hu v) (by norm_num)

theorem E_sub (u v w : Wave P) : E u (v-w) = E u v + E u w - 2 * prodR v (L u w) := by
  rw [E,L_sub,sub_left,sub_right,sub_right,prodR_comm w (L u v),← L_symm]
  unfold E
  ring

theorem diag_symm (f : Config P → ℝ) (v w : Wave P) :
    prodR v (diagonalSpin f w) = prodR (diagonalSpin f v) w := by
  simp only [prodR,pairing,diagonalSpin,map_mul,Complex.conj_ofReal]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem diag_cross (f : Config P → ℝ) (v w : Wave P) :
    prodR (diagonalSpin f (v+w)) (v+w) - prodR (diagonalSpin f (v-w)) (v-w)
      = 4 * prodR (diagonalSpin f v) w := by
  have h₁ : diagonalSpin f (v+w) = diagonalSpin f v + diagonalSpin f w :=
    funext fun σ => mul_add _ _ _
  have h₂ : diagonalSpin f (v-w) = diagonalSpin f v - diagonalSpin f w :=
    funext fun σ => mul_sub _ _ _
  rw [h₁,h₂,add_left,sub_left,add_right,add_right,sub_right,sub_right,
    prodR_comm (diagonalSpin f w) v,diag_symm]
  ring

theorem diag_expect (f : Config P → ℝ) (v : Wave P) :
    prodR (diagonalSpin f v) v = ∑ σ, f σ * ‖v σ‖^2 := by
  simp only [prodR,pairing,diagonalSpin,map_mul,Complex.conj_ofReal,Complex.re_sum,
    mul_assoc,Complex.re_ofReal_mul,self_dot]

theorem B_contact (a : Site P → ℝ) (v w : Wave P) :
    prodR (diagonalSpin (mode a) (turn v)) (-Complex.I • turn w) = prodR (B a v) w := by
  have h : diagonalSpin (mode a) (turn v) = -Complex.I • turn (B a v) := by
    rw [turn_B,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rw [h,scale_both,norm_neg,Complex.norm_I,one_pow,one_mul,prodR,turn_pair]
  rfl

theorem B_energy (a : Site P → ℝ) (u v : Wave P) :
    E u (B a v) = E u (diagonalSpin (mode a) (turn v)) := by
  rw [← E_turn u (B a v),turn_B,E_scale,Complex.norm_I,one_pow,one_mul]

end Bilayer.Response
