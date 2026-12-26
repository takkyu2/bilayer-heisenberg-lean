module

public import Bilayer.Ladder.Ray
public import Bilayer.Ladder.Exclude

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


open Bilayer.Order

theorem variational {g b : ℝ} (hg : 0 ≤ g) (h : Strip.March T ρ q a)
    (z : Fin n) {D A : Data n} (hA : Tested D A)
    (ht : expense T ρ z isotropic D A g < w * (-4*b)) :
    ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u → b < binding u := by
  have he := exclude (coef_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one) h z hA ht
  have hh : Tendsto (fun l : ℕ => 2*l+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => by change i ≤ 2*i+1; omega) tendsto_id
  filter_upwards [hh.eventually he, eventually_gt_atTop 0] with l hl hl' u hu
  by_contra! hb
  have hv := ray hg hl' hu
  apply hl
  have hr : Rayleigh (periodic isotropic g (side l)) (2 * (-4 * b) * (side l:ℝ)^2) :=
    hv.mono (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  change Rayleigh (periodic isotropic g (2*l+1+1))
    (2 * (-4 * b) * ((2*l+1+1:ℕ):ℝ)^2) at hr
  push_cast at hr
  push_cast
  exact hr

end Bilayer.Ladder
