module

public import Bilayer.Pole.Spectral
public import Bilayer.Pole.Spins
public import Bilayer.Dynamic.Probe

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Ward
open XY (Op ev filterOp ev_add ev_sub ev_adjoint)

variable {X : Type} [Fintype X] {n : ℕ} {g : ℝ}
set_option maxHeartbeats 500000

def readout (v : XY.Wave X) (F : Op X) (a : X → ℝ) :=
  (ev v (field a * (F * field a))).re

theorem readout_eq (v : XY.Wave X) (F : Op X) (a : X → ℝ) :
    readout v F a = (ev (field a *ᵥ v) F).re := by
  rw [readout,← sandwich,mul_assoc,field_adj]

theorem field_add (a b : X → ℝ) : field (a+b) = field a + field b := by
  simp only [field,Pi.add_apply,Complex.ofReal_add,add_smul,sum_add_distrib]

theorem field_sub (a b : X → ℝ) : field (a-b) = field a - field b := by
  simp only [field,Pi.sub_apply,Complex.ofReal_sub,sub_smul,sum_sub_distrib]

theorem polarize (v : XY.Wave X) {F : Op X} (hf : F.IsHermitian) (a b : X → ℝ) :
    readout v F (a+b) - readout v F (a-b) =
      4 * (ev v (field b * (F * field a))).re := by
  have h := congrArg Complex.re (ev_adjoint v (field b * (F * field a)))
  rw [Complex.conj_re,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    field_adj,field_adj,hf.eq,mul_assoc] at h
  simp only [readout,field_add,field_sub,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,ev_sub,ev_add,Complex.sub_re,Complex.add_re,h]
  ring

variable {u : Wave (box n g)} {M : Wall n} {a : Vertex n → ℝ}

theorem readout_spectral (hu : mass u = 1) (t : ℝ) (a : Vertex n → ℝ) :
    readout (changeBasis g u) (filterOp (shifted u) t) a =
      spectral (box n g) u (Order.wave a u) t := by
  rw [readout_eq]
  erw [field_wave (n:=n) (g:=g) a u,filter_value _ _ hu]

theorem readout_probe (hu : mass u = 1) (k : ℕ) (a : Vertex n → ℝ) :
    readout (changeBasis g u) ((shifted u)^k) a = Dynamic.probe u a k := by
  rw [readout_eq]
  erw [field_wave (n:=n) (g:=g) a u,moment_value _ _ hu]
  rfl

/-- The plus sign includes the minus sign in `shadow`. -/
theorem spectral_wall (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : OnLeft M a) {t : ℝ} (ht : 0 < t) :
    spectral (box n g) u (Order.wave (a-shadow M a) u) t ≤
      spectral (box n g) u (Order.wave (a+shadow M a) u) t := by
  erw [← readout_spectral hu.1 t (a-shadow M a),← readout_spectral hu.1 t (a+shadow M a)]
  rw [← sub_nonneg,polarize _ (XY.filter_hermitian (shifted_hermitian _) ht)]
  exact mul_nonneg (by norm_num) (dynamic hg hu ht (paired ha))

theorem zero_wall (hg : 0 ≤ g) (hu : Ground (box n g) u) (ha : OnLeft M a) :
    Dynamic.probe u (a-shadow M a) 0 ≤ Dynamic.probe u (a+shadow M a) 0 := by
  erw [← readout_probe hu.1 0 (a-shadow M a),← readout_probe hu.1 0 (a+shadow M a)]
  rw [← sub_nonneg,pow_zero,polarize _ Matrix.isHermitian_one,one_mul]
  have hc := congrArg Complex.re
    (ev_adjoint (changeBasis g u) (field a * field (shadow M a)))
  rw [Complex.conj_re,Matrix.conjTranspose_mul,field_adj,field_adj] at hc
  rw [hc]
  exact mul_nonneg (by norm_num) (static hg hu (paired ha))

end Bilayer.Pole
