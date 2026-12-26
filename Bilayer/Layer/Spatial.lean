module

public import Bilayer.Layer.Invoice
public import Bilayer.Pole.Surface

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

def wave (z : Cell) (p : Mode n) :=
  harmonic (stratum p.2 p.1.1) z.1.natAbs * harmonic (stratum p.2 p.1.2) z.2.natAbs

def cov (z : Cell) (p : Mode n) := (wave z p + wave z (flipM p))/2

theorem cov_eq (z : Cell) (p : Mode n) : cov z p = phase z * orbit (site z) p := by
  rw [← cell_onGrid,site]
  have hs : sublatticeSign p.2 ^ (z.1.natAbs + z.2.natAbs) =
      if p.2 then phase z else 1 := by
    cases h : p.2 <;> simp [sublatticeSign,phase_pow]
  simp only [onGrid,cellPolynomial,hs,cov,wave,flipM,Prod.swap]
  unfold tau phase
  cases p.2 <;> cases flag z <;> norm_num [sublatticeSign] <;> ring

theorem cov_branch (z : Cell) (q : Rung n) (b : Bool) :
    cov z (branch q b) = dihedral q z := by
  have h (p : Coord n) (j : ℤ) :
      harmonic (cosC p) j.natAbs = cosC (p*(j : Coord n)) := by
    simpa [sublatticeSign,stratum] using harmonic_abs false p j
  have he : (branch q b).2 = b := rfl
  simp only [cov,wave,flipM,Prod.swap,he,(branch_coordinates q b).1,(branch_coordinates q b).2,h,dihedral]
  ring

theorem cov_mirror (z : Cell) (p : Mode n) : cov z (mirrorX p) = cov z p := by
  simp only [cov_eq,← cell_onGrid,onGrid_mirror]

def observe (I : Mode n → Rule) (F : ℝ → ℝ) (z : Cell) :=
  𝔼 p, cov z p * I p F

theorem observe_sym (I : Mode n → Rule) (F : ℝ → ℝ) :
    SquareSym (observe I F) := by
  constructor <;> intro i j
  · simp [observe,cov,wave]
  unfold observe
  refine expect_congr rfl fun p _ => ?_
  simp only [cov,wave,flipM,Prod.swap]
  ring

theorem observe_mono (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) (k : ℕ) :
    observe I (Pole.mono k) = input u k := by
  funext z
  rw [observe,input,← orbit_mean,expect_eq_sum_div_card,expect_eq_sum_div_card,
    ← mul_div_assoc,mul_sum]
  simp only [cov_eq,hI,mul_assoc]

end Bilayer.Layer
