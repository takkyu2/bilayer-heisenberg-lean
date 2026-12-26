module

public import Bilayer.Six.Remote

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-! Verifying a rectangle of the double sum does not require the full list of
arms to be present in the same kernel reduction. Either side can be split.
A final comparison only uses smaller integer row lists. -/

def Identifies (A B : List Arm) (D : Lin) : Prop :=
  ∀ {m : ℕ} {h : ℝ} (w : Wave (box m h)), val w D = val w (sparseEnergy A B)

variable {A B : List Arm} {D U V : Lin}

theorem Identifies.direct (h : together A B = D) : Identifies A B D := by
  intro m h' w
  rw [← h,together_eq,summarized_val]

def merge (U V : Lin) := plusRows (U.length+V.length) U V

theorem merge_val (U V : Lin) : val u (merge U V) = val u U + val u V :=
  plusRows_val _ U V

theorem Identifies.left (k : ℕ) (hl : Identifies (A.take k) B U)
    (hr : Identifies (A.drop k) B V) (h : merge U V = D) :
    Identifies A B D := by
  intro m t w
  rw [← h,merge_val,hl w,hr w,← val_append,← sparse_append_left,List.take_append_drop]

theorem Identifies.right (k : ℕ) (hl : Identifies A (B.take k) U)
    (hr : Identifies A (B.drop k) V) (h : merge U V = D) :
    Identifies A B D := by
  intro m t w
  rw [← h,merge_val,hl w,hr w,← sparse_append_right,List.take_append_drop]

theorem Identifies.five (h : Identifies (leftArms a) (rightArms a) D)
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) : val u D = 6912 * around u 5 a := by
  rw [h u]
  exact orbit5_val hn hg hu hx

end Bilayer.Dynamic.Six
