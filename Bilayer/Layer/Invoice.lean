module

public import Bilayer.Layer.Grid
public import XXZ.Tiled.SingletWaves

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

theorem invoice {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℝ, 0 ≤ g → g ≤ 4 → ∀ u : Wave (box n g), Ground (box n g) u →
    ∃ I : Mode n → Rule,
      (∀ p k, I p (Pole.mono k) = spectrum u p k) ∧
      (∀ p t, 0 < t → I p (ray t) = resolvent u p t) ∧
      margin Ledger.Singlet.terms (unroll Ledger.Singlet.result.1) (input u) -
          totalFee Ledger.Singlet.result - t ≤
        evenPart Ledger.Singlet.terms (input u) / Factor.unitPrice -
          (charge (program Ledger.Singlet.coefficients) I -
            strength (program Ledger.Singlet.coefficients) * atom I) := by
  have h := Remesh.grid_margin (D := Ledger.Singlet.terms) (by decide : 0 < Bank)
    Ledger.Singlet.screen_bound Ledger.Singlet.bound t ht
  have h' : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [h'.eventually h,eventually_gt_atTop 5] with n hn hn' g hg hg' u hu
  obtain ⟨I,hI,hr,hq⟩ := sheet_exists (by unfold side; omega) hg hg' hu
  refine ⟨I,hI,hr,?_⟩
  have he := hn (input u) _ (eligible hg' hu) (occupation _ hq)
  rw [off_charge] at he
  exact he

end Bilayer.Layer
