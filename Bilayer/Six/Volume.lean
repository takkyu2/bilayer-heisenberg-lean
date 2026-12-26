module

public import Bilayer.Six.Slide

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Site P}
set_option maxHeartbeats 12000000

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- Lagrange's identity for the real Pauli basis. Each triple carries one
skew component, giving the extra minus sign in the determinant. -/
theorem chir_product (hab : a ≠ b) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    chir a b c * chir d e f =
      scalar a d * scalar b f * scalar c e - scalar a d * scalar b e * scalar c f +
      scalar a e * scalar b d * scalar c f - scalar a e * scalar b f * scalar c d +
      scalar a f * scalar b e * scalar c d - scalar a f * scalar b d * scalar c e := by
  rw [chir_eq hab,chir_eq hde]
  simp only [crossX,crossT,crossR,scalar,mul_add,add_mul,sub_mul,mul_sub,mul_assoc,
    (X_X d b).eq,(X_X d b).left_comm,(X_T hbd.symm).eq,
    (X_T hbd.symm).left_comm,(X_R hbd.symm).eq,(X_R hbd.symm).left_comm,
    (X_T hbd).symm.eq,(X_T hbd).symm.left_comm,(T_T d b).eq,
    (T_T d b).left_comm,(R_T hbd).symm.eq,(R_T hbd).symm.left_comm,
    (X_R hbd).symm.eq,(X_R hbd).symm.left_comm,(R_T hbd.symm).eq,
    (R_T hbd.symm).left_comm,(R_R d b).eq,(R_R d b).left_comm,
    (X_X d c).eq,(X_X d c).left_comm,(X_T hcd.symm).eq,
    (X_T hcd.symm).left_comm,(X_R hcd.symm).eq,(X_R hcd.symm).left_comm,
    (X_T hcd).symm.eq,(X_T hcd).symm.left_comm,(T_T d c).eq,
    (T_T d c).left_comm,(R_T hcd).symm.eq,(R_T hcd).symm.left_comm,
    (X_R hcd).symm.eq,(X_R hcd).symm.left_comm,(R_T hcd.symm).eq,
    (R_T hcd.symm).left_comm,(R_R d c).eq,(R_R d c).left_comm,
    (X_X e b).eq,(X_X e b).left_comm,(X_T hbe.symm).eq,
    (X_T hbe.symm).left_comm,(X_R hbe.symm).eq,(X_R hbe.symm).left_comm,
    (X_T hbe).symm.eq,(X_T hbe).symm.left_comm,(T_T e b).eq,
    (T_T e b).left_comm,(R_T hbe).symm.eq,(R_T hbe).symm.left_comm,
    (X_R hbe).symm.eq,(X_R hbe).symm.left_comm,(R_T hbe.symm).eq,
    (R_T hbe.symm).left_comm,(R_R e b).eq,(R_R e b).left_comm,
    (X_X e c).eq,(X_X e c).left_comm,(X_T hce.symm).eq,
    (X_T hce.symm).left_comm,(X_R hce.symm).eq,(X_R hce.symm).left_comm,
    (X_T hce).symm.eq,(X_T hce).symm.left_comm,(T_T e c).eq,
    (T_T e c).left_comm,(R_T hce).symm.eq,(R_T hce).symm.left_comm,
    (X_R hce).symm.eq,(X_R hce).symm.left_comm,(R_T hce.symm).eq,
    (R_T hce.symm).left_comm,(R_R e c).eq,(R_R e c).left_comm,
    (X_X e d).eq,(X_X e d).left_comm,(X_T hde.symm).eq,
    (X_T hde.symm).left_comm,(X_R hde.symm).eq,(X_R hde.symm).left_comm,
    (X_T hde).symm.eq,(X_T hde).symm.left_comm,(T_T e d).eq,
    (T_T e d).left_comm,(R_T hde).symm.eq,(R_T hde).symm.left_comm,
    (X_R hde).symm.eq,(X_R hde).symm.left_comm,(R_T hde.symm).eq,
    (R_T hde.symm).left_comm,(R_R e d).eq,(R_R e d).left_comm,
    (X_X f b).eq,(X_X f b).left_comm,(X_T hbf.symm).eq,
    (X_T hbf.symm).left_comm,(X_R hbf.symm).eq,(X_R hbf.symm).left_comm,
    (X_T hbf).symm.eq,(X_T hbf).symm.left_comm,(T_T f b).eq,
    (T_T f b).left_comm,(R_T hbf).symm.eq,(R_T hbf).symm.left_comm,
    (X_R hbf).symm.eq,(X_R hbf).symm.left_comm,(R_T hbf.symm).eq,
    (R_T hbf.symm).left_comm,(R_R f b).eq,(R_R f b).left_comm,
    (X_X f c).eq,(X_X f c).left_comm,(X_T hcf.symm).eq,
    (X_T hcf.symm).left_comm,(X_R hcf.symm).eq,(X_R hcf.symm).left_comm,
    (X_T hcf).symm.eq,(X_T hcf).symm.left_comm,(T_T f c).eq,
    (T_T f c).left_comm,(R_T hcf).symm.eq,(R_T hcf).symm.left_comm,
    (X_R hcf).symm.eq,(X_R hcf).symm.left_comm,(R_T hcf.symm).eq,
    (R_T hcf.symm).left_comm,(R_R f c).eq,(R_R f c).left_comm,
    (X_X f d).eq,(X_X f d).left_comm,(X_T hdf.symm).eq,
    (X_T hdf.symm).left_comm,(X_R hdf.symm).eq,(X_R hdf.symm).left_comm,
    (X_T hdf).symm.eq,(X_T hdf).symm.left_comm,(T_T f d).eq,
    (T_T f d).left_comm,(R_T hdf).symm.eq,(R_T hdf).symm.left_comm,
    (X_R hdf).symm.eq,(X_R hdf).symm.left_comm,(R_T hdf.symm).eq,
    (R_T hdf.symm).left_comm,(R_R f d).eq,(R_R f d).left_comm,
    (X_X f e).eq,(X_X f e).left_comm,(X_T hef.symm).eq,
    (X_T hef.symm).left_comm,(X_R hef.symm).eq,(X_R hef.symm).left_comm,
    (X_T hef).symm.eq,(X_T hef).symm.left_comm,(T_T f e).eq,
    (T_T f e).left_comm,(R_T hef).symm.eq,(R_T hef).symm.left_comm,
    (X_R hef).symm.eq,(X_R hef).symm.left_comm,(R_T hef.symm).eq,
    (R_T hef.symm).left_comm,(R_R f e).eq,(R_R f e).left_comm]
  abel

end Bilayer.Dynamic.Six
