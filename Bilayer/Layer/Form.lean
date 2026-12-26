module

public import Bilayer.Layer.Support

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

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

def evens (C : Chart) :=
  byEven C 0 zeroRow ++ byEven C 1 secondRow ++ byEven C 2 fourthRow

def odds (T : Chart) :=
  byOdd T 1 1 firstRow ++ byOdd T 2 3 thirdRow ++ byOdd T 3 5 fifthRow

def form : Lin := evens Ledger.Singlet.terms ++ odds (unroll Ledger.Singlet.result.1)
def scale : ℝ := 6912 * Factor.unitPrice

theorem scale_pos : 0 < scale := mul_pos (by norm_num) Ledger.unit_pos

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem evens_val {C : Chart} (hs : fits C 1 8) (hf : fits C 2 4) :
    Six.val u (evens C) = 6912 * evenPart C (input u) := by
  rw [evens,evenPart,Six.val_append,Six.val_append,mul_add,mul_add]
  rw [val_even C 0 zeroRow (fun i _ j _ _ => zero_val hg hu (i,j)),
    val_even C 1 secondRow (fun i hi j hj h => second_row_val hn hg hu (in_box hs hi hj h)),
    val_even C 2 fourthRow (fun i hi j hj h => fourth_row_val hn hg hu (in_box hf hi hj h))]

theorem odds_val (T : Chart) :
    Six.val u (odds T) = 6912 * oddPart T (input u) := by
  rw [odds,oddPart,Six.val_append,Six.val_append,mul_add,mul_add]
  rw [val_odd T 1 1 firstRow (fun _ => first_row_val hn hg hu),
    val_odd T 2 3 thirdRow (fun _ => third_row_val hn hg hu),
    val_odd T 3 5 fifthRow (fun _ => fifth_row_val hn hg hu)]

theorem form_val :
    Six.val u form = scale * (bill u + totalFee Ledger.Singlet.result) := by
  rw [form,Six.val_append,evens_val hn hg hu second_box fourth_box,
    odds_val hn hg hu,bill,sub_add_cancel,margin,scale,← mul_add,mul_assoc,
    mul_div_cancel₀ _ Ledger.unit_pos.ne']

omit hn hg hu in
theorem bragg_of_form (h : 0 < g) (h' : g ≤ 4) {ω : State} (hω : Bulk g ω)
    {b : ℝ} (hf : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      scale * (rate * b + totalFee Ledger.Singlet.result) ≤ Six.val u form) :
    b ≤ bragg ω := by
  apply bragg_of_bill h h' hω
  filter_upwards [hf,eventually_ge_atTop 6] with n he hn u hu
  have hv := he u hu
  rw [form_val (by unfold side; omega) h.le hu] at hv
  exact le_of_add_le_add_right (le_of_mul_le_mul_left hv scale_pos)

end Bilayer.Layer
