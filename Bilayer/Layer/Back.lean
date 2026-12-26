module

public import Bilayer.Layer.Window
public import Bilayer.Layer.Fold

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY.Square.Bands.Rays XY.Square.Bands.Ledger

theorem credit_nonneg (hn : 8 ≤ n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (hr : ∀ p t, 0 < t → I p (ray t) = resolvent u p t)
    (j : Slot) (A B : Rows) :
    0 ≤ credit j A B (observe I (XY.Square.Bands.channel j)) := by
  have h (b : Bool) (C : Rows) :
      0 ≤ (-1:ℝ)^level j * contribution (level j) b C
        (observe I (XY.Square.Bands.channel j)) := by
    rw [contribution,mul_left_comm,mul_sum]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => row_channel hn hg hu hI hr j b _)
  rw [credit,mul_add]
  exact add_nonneg (h _ _) (h _ _)

theorem backs (hn : 8 ≤ n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (hr : ∀ p t, 0 < t → I p (ray t) = resolvent u p t)
    {C V : Chart} (hc : Backs C V) :
    charge (program V) I ≤ charge (program C) I := by
  rw [charge_eq,charge_eq]
  refine sum_le_sum fun j _ => ?_
  rcases hc j with h | ⟨A,B,h⟩
  · have he : program V j = program C j := by ext F; simp [program,h]
    rw [he]
  apply le_of_mul_le_mul_left _ unit_pos
  exact (le_add_of_nonneg_right (credit_nonneg hn hg hu hI hr j A B)).trans_eq
    (compares h (observe_sym I _))

open XY.Square.Bands.Spins

theorem paid (hn : 8 ≤ n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (hr : ∀ p t, 0 < t → I p (ray t) = resolvent u p t) :
    evenPart Ledger.Singlet.terms (input u) / Factor.unitPrice ≤
      charge (program Ledger.Singlet.coefficients) I := by
  rw [← charge_even (show Quiet Ledger.Singlet.terms from quiet _ _ _) hI]
  exact backs hn hg hu hI hr Ledger.Singlet.backs

end Bilayer.Layer
