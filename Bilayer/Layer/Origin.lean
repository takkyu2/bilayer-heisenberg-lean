module

public import Bilayer.Layer.Back
public import Bilayer.Resolution.Vanish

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

open Resolution

theorem mirror_zero (n : ℕ) (b : Bool) :
    mirrorX (branch (0:Rung n) b) = branch 0 b := by
  have h : edge n + edge n = 0 := by
    rw [edge,← Nat.cast_add,← two_mul]
    exact ZMod.natCast_self (side n)
  have he : -edge n = edge n := neg_eq_of_add_eq_zero_right h
  cases b <;> simp [branch,mirrorX,Resolution.corner,he]

theorem atom_eq (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) :
    atom I = peak u + intensity u (evenMode 0) / vol (box n g) := by
  have h₀ : (1 : ℝ → ℝ) = Pole.mono 0 := by ext; simp [Pole.mono]
  have h₁ : branch (0:Rung n) true = evenMode 0 := rfl
  have h₂ : branch (0:Rung n) false = (0,false) := rfl
  have h₃ : flipM (evenMode (0:Rung n)) = evenMode 0 := by
    simp [flipM,evenMode,Resolution.corner]
  rw [atom,h₀,average_apply,reflected_apply,reflected_apply,mirror_zero,mirror_zero,
    h₁,h₂,hI,hI,spectrum_zero,spectrum_zero,peak,vol_rungs]
  rw [show structureF u (evenMode 0) = intensity u (evenMode 0) by
    rw [structureF,h₃];ring]
  ring

theorem atom_le (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) :
    atom I ≤ peak u + zeroFee n g := by
  rw [atom_eq hI]
  exact add_le_add_right (div_le_div_of_nonneg_right (even_zero hn hg hu) (vol_pos _).le) _

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

def bill (u : Wave (box n g)) :=
  margin Ledger.Singlet.terms (unroll Ledger.Singlet.result.1) (input u) -
    totalFee Ledger.Singlet.result

def rate := strength (program Ledger.Singlet.coefficients)

theorem rate_pos : 0 < rate := Ledger.Singlet.normalization

theorem charge_bound {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℝ, 0 < g → g ≤ 4 → ∀ u : Wave (box n g), Ground (box n g) u →
      bill u ≤ rate * (peak u + zeroFee n g) + t := by
  filter_upwards [invoice ht,eventually_ge_atTop 8] with n h hn g hg hg' u hu
  obtain ⟨I,hI,hr,hle⟩ := h g hg.le hg' u hu
  have he := paid hn hg.le hu hI hr
  have h' := mul_le_mul_of_nonneg_left (atom_le (by omega) hg hu hI) rate_pos.le
  unfold bill rate at *
  linarith only [he,hle,h']

end Bilayer.Layer
