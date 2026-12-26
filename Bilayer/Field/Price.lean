module

public import Bilayer.Field.Install

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}
  {q : U} {a : ℝ}
variable {n m k : ℕ}


def gain (T : Bool → U → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) :=
  average T ρ (fun _ => pointSum w)

def outlay (T : Bool → U → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) (z : Fin n)
    (j : Weights) (D A : Data n) (s : ℝ) (m : ℕ) :=
  (Strip.block T ρ false m * (Film.test w m z j D A - s • extend w m)).trace

theorem price {j : Weights} (hj : ∀ a, 0 ≤ j a) {s u : ℝ}
    (hc : Rayleigh (closed j (m+1) - s • source (m+1) (m+1)) (u*(m+1:ℝ)^2))
    (h : Strip.March T ρ q a) (z : Fin n) {D A : Data n} (hA : Tested D A) :
    w * (u*(m+1:ℝ) - 3 * ∑ a, j a) ≤ outlay T ρ z j D A s (m+1) := by
  have hh := compare (m:=w) hj hc (control hA z false hj _) (control hA z true hj _)
  rw [← test_source _ _ _ hj,move_rayleigh] at hh
  have hv := hh.density (h.positive false (m+1))
  rw [h.normal,mul_one,Matrix.trace_mul_comm] at hv
  exact hv

theorem mean_outlay (h : Strip.March T ρ q a) (z : Fin n) (j : Weights) (D A : Data n) (s : ℝ) :
    Tendsto (fun m : ℕ => outlay T ρ z j D A s m / m) atTop
      (𝓝 (Film.cost T ρ z j D A - s * gain T ρ)) := by
  have hp : Tendsto (fun m : ℕ => (Strip.block T ρ false m * extend w m).trace / m)
      atTop (𝓝 (gain T ρ)) := h.mean (fun _ => pointSum w)
  simp only [outlay,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    sub_div,mul_div_assoc]
  exact (consistent h _ _ _ _).sub (hp.const_mul s)

end Bilayer.Field
