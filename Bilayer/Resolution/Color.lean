module

public import Bilayer.Resolution.Limit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Translating momentum by the checkerboard vector -/

def edge (n : ℕ) : Coord n := ↑(n+1)
def corner (n : ℕ) : Rung n := (edge n,edge n)
def sign (r : Rung n) : ℝ := sublatticeSign (shade r)

theorem edge_unit (n : ℕ) : unitC (edge n) = -1 := by
  have h : edge n + edge n = 0 := by
    rw [edge,← Nat.cast_add,← two_mul]
    exact ZMod.natCast_self (side n)
  have h' : edge n ≠ 0 := by
    have he : (edge n).val = n+1 := ZMod.val_natCast_of_lt (by unfold side; omega)
    intro e
    rw [e,ZMod.val_zero] at he
    omega
  have he : unitC (edge n)^2 = 1 := by rw [sq,← unitC_add,h,unitC_zero]
  exact (sq_eq_one_iff.mp he).resolve_left
    (fun e => h' ((cosC_eq_one _).mp (by rw [cosC,e,Complex.one_re])))

theorem gamma_corner (k : Rung n) : gamma (k + corner n) = - gamma k := by
  simp [gamma,cosC,corner,unitC_add,edge_unit]
  ring

theorem sign_sq (r : Rung n) : sign r ^ 2 = 1 := by
  unfold sign sublatticeSign
  split <;> norm_num

theorem sign_wrap (n : ℕ) (x : Cell) : sign (wrap n x) = (-1 : ℝ)^(x.1+x.2) := by
  simpa [sign,layerSite] using physical_sign n 0 x false

theorem sign_add (r s : Rung n) : sign (r + s) = sign r * sign s := by
  obtain ⟨x,rfl⟩ := wrap_onto n r
  obtain ⟨y,rfl⟩ := wrap_onto n s
  rw [← map_add,sign_wrap,sign_wrap,sign_wrap,← zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  abel

theorem char_corner (r : Rung n) : charC (corner n) r = (sign r : ℂ) := by
  obtain ⟨x,rfl⟩ := wrap_onto n r
  rw [sign_wrap,Complex.ofReal_zpow,Complex.ofReal_neg,Complex.ofReal_one,← edge_unit n]
  change unitC (edge n * (x.1:Coord n) + edge n * (x.2:Coord n)) = _
  rw [← mul_add,mul_comm,← Int.cast_add,← zsmul_eq_mul]
  exact AddChar.map_zsmul_eq_zpow (ZMod.stdAddChar (N:=side n)) _ _

theorem translated_char (k r : Rung n) :
    charC (k + corner n) r = (sign r : ℂ) * charC k r := by
  rw [← char_corner,charC,charC,charC,← unitC_add,Prod.fst_add,Prod.snd_add]
  congr 1
  ring

end Bilayer.Resolution
