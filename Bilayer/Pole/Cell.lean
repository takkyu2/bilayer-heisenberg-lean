module

public import Bilayer.Pole.Symmetric
public import Bilayer.Pole.Select

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


theorem harmonic_distance (s : Bool) (p : Coord n) (a : ℕ) :
    harmonic (stratum s p) a = sublatticeSign s ^ a * cosC (p*(a : Coord n)) := by
  let z : Mode n := ((p,0),s)
  have he : stratum s p = (rotor false z).re := (rotor_re false z).symm
  rw [he,harmonic_pow _ (rotor_norm _ _)]
  change (((sublatticeSign s : ℂ) * unitC p)^a).re = _
  rw [mul_pow,unit_power,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.ofReal_re]
  rfl

theorem harmonic_abs (s : Bool) (p : Coord n) (j : ℤ) :
    harmonic (stratum s p) j.natAbs = sublatticeSign s ^ j.natAbs * cosC (p*(j : Coord n)) := by
  rw [harmonic_distance]
  cases j with
  | ofNat => simp
  | negSucc i =>
    have ht : (Int.negSucc i : Coord n) = -((↑(i+1:ℕ)) : Coord n) := by
      rw [show Int.negSucc i = -((i+1:ℕ):ℤ) by omega,Int.cast_neg,Int.cast_natCast]
    rw [ht,mul_neg,cosC_neg]
    rfl

/-- The layer multiplier is expressed in the sublattice address convention.
Each odd planar displacement toggles the parity one additional time. -/
def cellPolynomial (x : Addr) (s : Bool) (a b : ℝ) :=
  let i := x.1.1.natAbs
  let j := x.1.2.natAbs
  tau s x.2 * sublatticeSign s ^ (i+j) *
    ((harmonic a i * harmonic b j + harmonic a j * harmonic b i) / 2)

def onGrid (v : Bool → ℝ → ℝ → ℝ) (p : Mode n) :=
  v p.2 (stratum p.2 p.1.1) (stratum p.2 p.1.2)

theorem onGrid_mirror (v : Bool → ℝ → ℝ → ℝ) (p : Mode n) :
    onGrid v (mirrorX p) = onGrid v p := by
  simp [onGrid,mirrorX,stratum]

theorem cell_onGrid (x : Addr) (p : Mode n) :
    onGrid (cellPolynomial x) p = orbit x p := by
  have eq (i : ℕ) : (sublatticeSign p.2 ^ i)^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul]
    have hp : sublatticeSign p.2 ^ 2 = 1 := by
      unfold sublatticeSign
      split <;> norm_num
    rw [hp,one_pow]
  simp only [onGrid,cellPolynomial,harmonic_abs,orbit,dihedral,pow_add]
  set a := sublatticeSign p.2 ^ x.1.1.natAbs
  set b := sublatticeSign p.2 ^ x.1.2.natAbs
  have h : (a*b)^2 = 1 := by rw [mul_pow,show a^2 = 1 from eq _,show b^2 = 1 from eq _,one_mul]
  linear_combination (norm := (unfold dihedral; ring)) tau p.2 x.2 * dihedral p.1 x.1 * h

end Bilayer.Pole
