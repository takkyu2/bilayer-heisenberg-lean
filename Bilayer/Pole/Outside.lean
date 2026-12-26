module

public import Bilayer.Pole.Pulse

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Ward RP Bilayer.Dynamic
open XY (Op ev ev_adjoint ev_smul adOp iter_adjoint iter_action)

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {X : Type} [Fintype X] {v : XY.Wave X} {H A B : Op X}
set_option maxHeartbeats 500000

theorem remote_odd {k : ℕ} (hk : Odd k) (hh : H.IsHermitian)
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hv : H *ᵥ v = 0) (hc : Commute ((adOp H)^[k] A) B) :
    (ev v (B * (H^k * A))).re = 0 := by
  have hm := congrArg Complex.re (ev_adjoint v (B * (adOp H)^[k] A))
  rw [Complex.conj_re,Matrix.conjTranspose_mul,hb.eq,iter_adjoint hh ha,
    hk.neg_one_pow,Matrix.smul_mul,hc.eq,ev_smul,neg_one_mul,Complex.neg_re] at hm
  have he : ev v (B * (H^k * A)) = ev v (B * (adOp H)^[k] A) := by
    unfold ev
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      iter_action hv]
  rw [he]
  linarith

theorem outside {k : ℕ} (hu : Ground (box n g) u) (hk : Odd k)
    {i j : Vertex n} (h : ¬ reach (pulse j) k i) : data u i j k = 0 := by
  have h₀ := (nested_support u (pulse j) (cut false 0) k).1 i h
  have hv : Commute (nested u (pulse j) k) (field (pulse i)) := by
    have hbit : field (pulse i) = zBit i := by
      simp [field,pulse,ite_smul]
    rw [hbit]
    exact ((h₀ true).mul_right (h₀ false)).sub_right ((h₀ false).mul_right (h₀ true))
  have hh := remote_odd hk (shifted_hermitian u)
    (show (field (pulse j)).IsHermitian from field_adj _)
    (show (field (pulse i)).IsHermitian from field_adj _) (shifted_kernel hu) hv
  rw [pulse_readout hu.1] at hh
  linarith only [hh]

end Bilayer.Pole
