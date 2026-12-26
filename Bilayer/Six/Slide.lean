module

public import Bilayer.Six.Cross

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
set_option maxHeartbeats 1800000

set_option linter.unusedSimpArgs false

theorem chir_slide (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : Site P) :
    chir a b c * scalar a d =
      scalar a b * scalar c d - scalar a c * scalar b d + chir b c d := by
  rw [chir_eq hab,chir_eq hbc]
  simp only [crossX,crossT,crossR,scalar,mul_add,add_mul,sub_mul,mul_sub,mul_assoc,
    (X_X b a).eq,(X_X b a).left_comm,(X_T hab.symm).eq,
    (X_T hab.symm).left_comm,(X_R hab.symm).eq,(X_R hab.symm).left_comm,
    (X_T hab).symm.eq,(X_T hab).symm.left_comm,(T_T b a).eq,
    (T_T b a).left_comm,(R_T hab).symm.eq,(R_T hab).symm.left_comm,
    (X_R hab).symm.eq,(X_R hab).symm.left_comm,(R_T hab.symm).eq,
    (R_T hab.symm).left_comm,(R_R b a).eq,(R_R b a).left_comm,
    (X_X c a).eq,(X_X c a).left_comm,(X_T hac.symm).eq,
    (X_T hac.symm).left_comm,(X_R hac.symm).eq,(X_R hac.symm).left_comm,
    (X_T hac).symm.eq,(X_T hac).symm.left_comm,(T_T c a).eq,
    (T_T c a).left_comm,(R_T hac).symm.eq,(R_T hac).symm.left_comm,
    (X_R hac).symm.eq,(X_R hac).symm.left_comm,(R_T hac.symm).eq,
    (R_T hac.symm).left_comm,(R_R c a).eq,(R_R c a).left_comm,
    (X_X c b).eq,(X_X c b).left_comm,(X_T hbc.symm).eq,
    (X_T hbc.symm).left_comm,(X_R hbc.symm).eq,(X_R hbc.symm).left_comm,
    (X_T hbc).symm.eq,(X_T hbc).symm.left_comm,(T_T c b).eq,
    (T_T c b).left_comm,(R_T hbc).symm.eq,(R_T hbc).symm.left_comm,
    (X_R hbc).symm.eq,(X_R hbc).symm.left_comm,(R_T hbc.symm).eq,
    (R_T hbc.symm).left_comm,(R_R c b).eq,(R_R c b).left_comm]
  simp only [← mul_assoc,XX,TT,RR,XT,TX',XR,RX,TR,RT,Order.op_neg_mul,one_mul]
  abel

theorem chir_turn (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chir b c a = chir a b c := by
  rw [chir_eq hbc,chir_eq hab]
  simp only [crossX,crossT,crossR,scalar,mul_add,add_mul,sub_mul,mul_sub,mul_assoc,
    (X_X b a).eq,(X_X b a).left_comm,(X_T hab.symm).eq,
    (X_T hab.symm).left_comm,(X_R hab.symm).eq,(X_R hab.symm).left_comm,
    (X_T hab).symm.eq,(X_T hab).symm.left_comm,(T_T b a).eq,
    (T_T b a).left_comm,(R_T hab).symm.eq,(R_T hab).symm.left_comm,
    (X_R hab).symm.eq,(X_R hab).symm.left_comm,(R_T hab.symm).eq,
    (R_T hab.symm).left_comm,(R_R b a).eq,(R_R b a).left_comm,
    (X_X c a).eq,(X_X c a).left_comm,(X_T hac.symm).eq,
    (X_T hac.symm).left_comm,(X_R hac.symm).eq,(X_R hac.symm).left_comm,
    (X_T hac).symm.eq,(X_T hac).symm.left_comm,(T_T c a).eq,
    (T_T c a).left_comm,(R_T hac).symm.eq,(R_T hac).symm.left_comm,
    (X_R hac).symm.eq,(X_R hac).symm.left_comm,(R_T hac.symm).eq,
    (R_T hac.symm).left_comm,(R_R c a).eq,(R_R c a).left_comm,
    (X_X c b).eq,(X_X c b).left_comm,(X_T hbc.symm).eq,
    (X_T hbc.symm).left_comm,(X_R hbc.symm).eq,(X_R hbc.symm).left_comm,
    (X_T hbc).symm.eq,(X_T hbc).symm.left_comm,(T_T c b).eq,
    (T_T c b).left_comm,(R_T hbc).symm.eq,(R_T hbc).symm.left_comm,
    (X_R hbc).symm.eq,(X_R hbc).symm.left_comm,(R_T hbc.symm).eq,
    (R_T hbc.symm).left_comm,(R_R c b).eq,(R_R c b).left_comm]
  simp only [← mul_assoc,XX,TT,RR,XT,TX',XR,RX,TR,RT,Order.op_neg_mul,one_mul]
  abel

end Bilayer.Dynamic.Six
