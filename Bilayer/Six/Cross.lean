module

public import Bilayer.Six.Tilted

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

def crossX (i j : Site P) := Order.T i * R j - R i * Order.T j
def crossT (i j : Site P) := R i * X j - X i * R j
def crossR (i j : Site P) := X i * Order.T j - Order.T i * X j
def chir (i j k : Site P) := scalar i j * scalar i k - scalar j k

set_option linter.unusedSimpArgs false in
theorem chir_eq (hab : a ≠ b) (c : Site P) :
    chir a b c = X a * crossX b c + Order.T a * crossT b c + R a * crossR b c := by
  simp only [chir,crossX,crossT,crossR,scalar,mul_add,add_mul,sub_mul,mul_sub,mul_assoc,
    (X_X b a).eq,(X_X b a).left_comm,(X_T hab.symm).eq,
    (X_T hab.symm).left_comm,(X_R hab.symm).eq,(X_R hab.symm).left_comm,
    (X_T hab).symm.eq,(X_T hab).symm.left_comm,(T_T b a).eq,
    (T_T b a).left_comm,(R_T hab).symm.eq,(R_T hab).symm.left_comm,
    (X_R hab).symm.eq,(X_R hab).symm.left_comm,(R_T hab.symm).eq,
    (R_T hab.symm).left_comm,(R_R b a).eq,(R_R b a).left_comm]
  simp only [← mul_assoc,XX,TT,RR,XT,TX',XR,RX,TR,RT,Order.op_neg_mul,one_mul]
  abel

theorem chir_rev (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chir a c b = - chir a b c := by
  have h : scalar a b * scalar a c + scalar a c * scalar a b =
      scalar b c + scalar b c := by
    apply LinearMap.ext
    intro v
    exact scalar_triangle hab hac hbc v
  rw [chir,chir,scalar_comm c b,show scalar a c * scalar a b = _ from eq_sub_of_add_eq' h]
  abel

end Bilayer.Dynamic.Six
