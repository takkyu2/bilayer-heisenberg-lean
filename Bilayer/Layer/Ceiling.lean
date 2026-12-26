module

public import Bilayer.Layer.Eligible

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

theorem ceiling {M : Moments} (he : Eligible M) (a b : ℕ) (x y : ℝ) :
    expand M (a+b) x y ≤ (disc (a+b)).card *
      (XY.Square.Bands.cost a * XY.Square.Bands.cost b) := by
  rw [XY.Square.Bands.expand,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (basis_bound ..)).trans (he z a b)

theorem limits_of_eligible {M : Moments} {w : Law} {x y : ℝ} (he : Eligible M)
    (h₁ : w (fun t => t^1) = expand M 1 x y)
    (h₃ : w (fun t => t^3) = expand M 3 x y)
    (h₅ : w (fun t => t^5) = expand M 5 x y) : Limits w := by
  constructor
  · rw [h₁]
    exact (ceiling he 0 1 x y).trans (by
      norm_num [show (disc 1).card = 5 from by decide +kernel,XY.Square.Bands.cost,Nat.factorial])
  · rw [h₃]
    exact (ceiling he 1 2 x y).trans (by
      norm_num [show (disc 3).card = 25 from by decide +kernel,XY.Square.Bands.cost,Nat.factorial])
  · rw [h₅]
    exact (ceiling he 2 3 x y).trans (by
      norm_num [show (disc 5).card = 61 from by decide +kernel,XY.Square.Bands.cost,Nat.factorial])

end Bilayer.Layer
