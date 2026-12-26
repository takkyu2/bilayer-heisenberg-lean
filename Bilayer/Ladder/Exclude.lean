module

public import Bilayer.Ladder.Price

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


theorem exclude {j : Weights} (hj : ∀ a, 0 ≤ j a) {g u : ℝ}
    (h : Strip.March T ρ q a) (z : Fin n) {D A : Data n} (hA : Tested D A)
    (ht : expense T ρ z j D A g < w * u) :
    ∀ᶠ m : ℕ in atTop,
      ¬Rayleigh (periodic j g (m+1)) (2*u*(m+1:ℝ)^2) := by
  have hm := mean_outlay h z j D A g
  have hh : Tendsto (fun m : ℕ => w * u - (w * (6 * ∑ a, j a))/(m:ℝ)) atTop (𝓝 (w*u)) := by
    simpa using ((tendsto_const_nhds (x:=(w:ℝ)*u)).sub
      (tendsto_const_nhds (x:=(w:ℝ)*(6 * ∑ a, j a)) |>.div_atTop tendsto_natCast_atTop_atTop))
  obtain ⟨f,hf,hf'⟩ := exists_between ht
  have he := ((hm.eventually (gt_mem_nhds hf)).and (hh.eventually (lt_mem_nhds hf'))).mono
    (fun _ h => lt_trans h.1 h.2)
  have hup : Tendsto (fun m : ℕ => 2*(m+1)) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun m => by change m ≤ 2*(m+1); omega) tendsto_id
  filter_upwards [hup.eventually he] with m hlt
  intro hc
  have hp := price hj hc h z hA
  push_cast at hlt
  apply not_le.mpr hlt
  convert div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 2*(m+1)) using 1
  field_simp

end Bilayer.Ladder
