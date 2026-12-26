module

public import Bilayer.Layer.Color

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

def input (u : Wave (box n g)) : Moments := fun k z => phase z * around u k (site z)

theorem reach (k : ℕ) : reachSet k = disc k ×ˢ (univ : Finset Bool) := by
  ext x
  simp only [in_reach,mem_product,mem_disc,mem_univ,and_true]
  unfold XY.Square.SwapTail.count
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs,← Nat.cast_add]
  exact Nat.cast_le

theorem pair_contributes (u : Wave (box n g)) (q : Rung n) (k : ℕ) (z : Cell) :
    ∑ b : Bool, ((orbit (z,b) (branch q false) * around u k (z,b) +
      orbit (z,b) (branch q true) * around u k (z,b)) / 2) =
      dihedral q z * input u k z := by
  simp only [← add_mul,layer_factor]
  rw [Fintype.sum_bool,input,site]
  cases flag z <;> simp <;> ring

theorem average_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) (q : Rung n) :
    average I q (Pole.mono k) = ∑ z ∈ disc k, dihedral q z * input u k z := by
  rw [average_apply,reflected_odd hu hk hn hI,reflected_odd hu hk hn hI,
    oddSymbol,oddSymbol,← sum_add_distrib,sum_div,reach,sum_product]
  exact sum_congr rfl fun z _ => pair_contributes u q k z

end Bilayer.Layer
