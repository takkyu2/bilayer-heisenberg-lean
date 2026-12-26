module

public import Bilayer.Layer.Measure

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

theorem reflected_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) (p : Mode n) :
    reflected I p (Pole.mono k) = oddSymbol u k p := by
  rw [reflected_apply,hI,hI,odd_both hu hk hn,odd_both hu hk hn,oddSymbol,
    reindex_around (fun x => orbit x p) (by intros; exact orbit_orient ..)]
  change ((∑ x ∈ reachSet k, pairChar x p * Dynamic.central u k x) / _ +
    (∑ x ∈ reachSet k, pairChar x (mirrorX p) * Dynamic.central u k x) / _) / 2 = _
  rw [← add_div,← sum_add_distrib,div_right_comm,sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul,mirrorX_pair]
  ring

/-- Colour bit for a displacement in a single physical sheet. -/
def flag (z : Cell) : Bool := decide (Odd (z.1.natAbs + z.2.natAbs))
def site (z : Cell) : Addr := (z,flag z)
def phase (z : Cell) := sublatticeSign (flag z)

theorem phase_pow (z : Cell) :
    (-1:ℝ)^(z.1.natAbs + z.2.natAbs) = phase z := by
  unfold phase flag sublatticeSign
  split
  · rename_i h
    exact (of_decide_eq_true h : Odd _).neg_one_pow
  · rename_i h
    exact (Nat.not_odd_iff_even.mp (fun h' => h (decide_eq_true h'))).neg_one_pow

theorem branch_coordinates (q : Rung n) (b : Bool) :
    stratum b (branch q b).1.1 = cosC q.1 ∧ stratum b (branch q b).1.2 = cosC q.2 := by
  cases b <;> simp [stratum,branch,sublatticeSign,cosC,Resolution.corner,unitC_add,
    Resolution.edge_unit]

theorem layer_factor (q : Rung n) (z : Cell) (l : Bool) :
    orbit (z,l) (branch q false) + orbit (z,l) (branch q true) =
      if l=flag z then 2 * phase z * dihedral q z else 0 := by
  rw [← cell_onGrid,← cell_onGrid]
  have e : dihedral q z =
      (harmonic (cosC q.1) z.1.natAbs * harmonic (cosC q.2) z.2.natAbs +
       harmonic (cosC q.1) z.2.natAbs * harmonic (cosC q.2) z.1.natAbs)/2 := by
    have h (p : Coord n) (j : ℤ) :
        harmonic (cosC p) j.natAbs = cosC (p*(j : Coord n)) := by
      simpa [sublatticeSign,stratum] using harmonic_abs false p j
    simp only [dihedral,h]
  rw [e]
  have he (b : Bool) : (branch q b).2 = b := rfl
  simp only [onGrid,he,cellPolynomial,(branch_coordinates q false).1,
    (branch_coordinates q false).2,(branch_coordinates q true).1,
    (branch_coordinates q true).2]
  simp only [↓reduceIte, tau,sublatticeSign, Bool.false_eq_true,one_pow,phase_pow]
  unfold phase
  cases l <;> cases h : flag z <;> norm_num [sublatticeSign] <;> ring

end Bilayer.Layer
