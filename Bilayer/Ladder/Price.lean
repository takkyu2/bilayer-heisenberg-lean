module

public import Bilayer.Ladder.Compare

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}

variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}
  {q : U} {a : ℝ}


def expense (T : Bool → U → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) (z : Fin n)
    (j : Weights) (D A : Data n) (g : ℝ) :=
  average T ρ (fun _ => interior w j) +
    (average T ρ (vertical w j g) + average T ρ (fun _ => across w j)) +
    average T ρ (rim w z j D A)

def outlay (T : Bool → U → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) (z : Fin n)
    (j : Weights) (D A : Data n) (g : ℝ) (m : ℕ) :=
  (Strip.block T ρ false m * display w m z j g D A).trace

theorem price {j : Weights} (hj : ∀ a, 0 ≤ j a) {g u : ℝ}
    (hc : Rayleigh (periodic j g (m+1)) (2*u*(m+1:ℝ)^2))
    (h : Strip.March T ρ q a) (z : Fin n) {D A : Data n} (hA : Tested D A) :
    w * (2*u*(m+1:ℝ) - 6 * ∑ a, j a) ≤ outlay T ρ z j D A g (2*(m+1)) := by
  have hh := compare (m:=w) hj hc (control hA z false hj _) (control hA z true hj _)
  rw [← install _ _ _ hj,move_rayleigh] at hh
  have hv := hh.density (h.positive false (2*(m+1)))
  rw [h.normal,mul_one,Matrix.trace_mul_comm] at hv
  exact hv

theorem mean_outlay (h : Strip.March T ρ q a) (z : Fin n) (j : Weights) (D A : Data n) (g : ℝ) :
    Tendsto (fun m : ℕ => outlay T ρ z j D A g m / m) atTop
      (𝓝 (expense T ρ z j D A g)) := by
  simp only [outlay,display,Matrix.mul_add,trace_add,add_div]
  exact ((h.mean (fun _ => interior w j)).add ((h.mean (vertical w j g)).add
    (h.mean (fun _ => across w j)))).add (h.mean (rim w z j D A))

end Bilayer.Ladder
