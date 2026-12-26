module

public import Bilayer.Field.Price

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
variable {n : ℕ}

/-- A closed plane of side m+1 cannot have a larger Rayleigh lower bound
    asymptotically than the variational estimate of the strip. -/
theorem exclude {j : Weights} (hj : ∀ a, 0 ≤ j a) {s u : ℝ}
    (h : Strip.March T ρ q a) (z : Fin n) {D A : Data n} (hA : Tested D A)
    (ht : Film.cost T ρ z j D A - s * gain T ρ < w * u) :
    ∀ᶠ m : ℕ in atTop,
      ¬Rayleigh (closed j (m+1) - s • source (m+1) (m+1)) (u*(m+1:ℝ)^2) := by
  have hm := mean_outlay h z j D A s
  have hh : Tendsto (fun m : ℕ => w * u - (w * (3 * ∑ a, j a))/(m:ℝ)) atTop (𝓝 (w*u)) := by
    simpa using ((tendsto_const_nhds (x:=(w:ℝ)*u)).sub
      (tendsto_const_nhds (x:=(w:ℝ)*(3 * ∑ a, j a)) |>.div_atTop tendsto_natCast_atTop_atTop))
  obtain ⟨f,hf,hf'⟩ := exists_between ht
  have he := ((hm.eventually (gt_mem_nhds hf)).and (hh.eventually (lt_mem_nhds hf'))).mono
    (fun _ h => lt_trans h.1 h.2)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with m hlt
  intro hc
  have hp := price hj hc h z hA
  push_cast at hlt
  apply not_le.mpr hlt
  convert div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ m+1) using 1
  field_simp

end Bilayer.Field
