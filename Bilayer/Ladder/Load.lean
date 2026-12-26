module

public import Bilayer.Ladder.Rect
public import Bilayer.Ladder.Local
public import Bilayer.Ladder.Links
public import Bilayer.Ladder.Cut

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


theorem loaded [NeZero m] (g : ℝ) (ψ : XY.Wave (ArraySite m)) :
    (XY.ev ψ (loadRect m (2*m) (periodic isotropic g m))).re =
      -amount m g (XY.Square.Bath.base spinFrame ψ) := by
  simp only [periodic,isotropic,map_neg,map_add,map_sum,rect_scale,XY.ev_neg,XY.ev_add,XY.ev_sum,
    XY.ev_smul,Complex.neg_re,Complex.add_re,Complex.re_sum,Complex.re_ofReal_mul,
    rect_edge (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one,amount,spinFrame]

theorem charge {P : Period} (v : Wave P) :
    -(bonds P fun i j => mass v - 2 * swapCost v i j) = 4 * Bilayer.physical 1 P v := by
  rw [Bilayer.physical,energy_eq_bonds]
  simp only [bonds,Bilayer.weight,mul_sub,mul_left_comm (P.w _) 2,← Finset.sum_mul,
    ← Finset.mul_sum,sum_sub_distrib]
  ring

theorem realization {g : ℝ} (hg : 0 ≤ g) (hn : 0 < n)
    (ψ : XY.Wave (ArraySite (side n))) :
    ∃ v : Wave (box n g), mass v = XY.mass ψ ∧
      (XY.ev ψ (loadRect (side n) (2*side n) (periodic isotropic g (side n)))).re =
      4 * Bilayer.physical 1 (box n g) v := by
  obtain ⟨v,hm,h⟩ := rotate (place n g) ψ
  refine ⟨v,hm,?_⟩
  rw [loaded,← charge]
  exact congrArg Neg.neg (amount_eq hg hn (fun i j => by rw [swapCost_symm v i j]) h)

end Bilayer.Ladder
