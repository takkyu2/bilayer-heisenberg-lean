module

public import Bilayer.Layer.Sheet
public import Bilayer.Order.Radius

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

open Real

def angle (q : Coord n) : ℝ := (distance q:ℝ)/(n+1:ℕ)

theorem angle_mem (q : Coord n) : angle q ∈ Set.Icc (0:ℝ) 1 := by
  unfold angle
  have hq := ZMod.val_lt q
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact Nat.cast_le.mpr (by unfold distance; unfold side at *; omega)

theorem angle_cos (q : Coord n) (j : ℤ) : cosC (q*(j:Coord n)) = harm j (angle q) := by
  have h := ZMod.stdAddChar_coe (N:=side n) ((distance q:ℤ)*j)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast] at h
  have hc : cosC ((distance q:Coord n)*(j:Coord n)) = harm j (angle q) := by
    rw [cosC,unitC,h,harm,angle,side,← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  conv_lhs => arg 1; lhs; rw [distance_spec q]
  split
  · exact hc
  rw [neg_mul,cosC_neg]
  exact hc

theorem angle_dispersion (q : Rung n) : dispersion (angle q.1) (angle q.2) = gamma q := by
  have h (x : Coord n) : cos (π*angle x) = cosC x := by
    simpa [harm] using (angle_cos x 1).symm
  simp only [dispersion,h,gamma]

theorem angle_basis (q : Rung n) (z : Cell) :
    dihedral q z = XY.Square.Bands.basis z (angle q.1) (angle q.2) := by
  simp only [dihedral,angle_cos,XY.Square.Bands.basis]

theorem grid_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) (q : Rung n) :
    average I q (fun z => z^k) = expand (input u) k (angle q.1) (angle q.2) := by
  change average I q (Pole.mono k) = _
  rw [average_odd hu hk hn hI,XY.Square.Bands.expand]
  simp only [angle_basis]

end Bilayer.Layer
