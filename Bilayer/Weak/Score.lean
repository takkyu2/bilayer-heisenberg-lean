module

public import Bilayer.Isolated.Detected

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {η : XY.State} {F : Finset Cell} {a : ℝ}

/-! # The full three-component spin in a fixed planar window

On the diagonal the spin Casimir is 3/4, regardless of the density of the
finite vector. At a density minimizer half filling gives the same value.
-/

def component (η : XY.State) (x y : Cell) :=
  if x = y then (3:ℝ)/4 else (XY.corr η x y).re + XY.Square.checkerCorr η x y

def score (F : Finset Cell) (η : XY.State) :=
  (∑ x ∈ F, ∑ y ∈ F, component η x y) / (F.card:ℝ)^2

theorem continuous_component (x y : Cell) :
    Continuous (fun η => component η x y) := by
  unfold component
  split
  · exact continuous_const
  exact (continuous_hop x y).add (continuous_checker x y)

theorem continuous_score (F : Finset Cell) : Continuous (score F) :=
  (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => continuous_component x y).div_const _

theorem component_minimizer (hm : XY.Square.Minimizes (1/2) 1 2 η) (x y : Cell) :
    component η x y = (XY.corr η x y).re + XY.Square.checkerCorr η x y := by
  unfold component
  split
  next he =>
    subst y
    have hd : (XY.corr η x x).re = XY.rho η := XY.diag_pair hm.1 x
    have hr := XY.Square.Instrument.half_rho (t:=1/2) (K:=1) (ω:=η)
      (by norm_num) (by norm_num) (by norm_num; exact hm)
    rw [XY.Square.checker_formula hm.1,XY.Square.stagger_unit,XY.Square.joint_diag hm.1,hd,hr]
    norm_num
  rfl

theorem score_minimizer (hm : XY.Square.Minimizes (1/2) 1 2 η) (F : Finset Cell) :
    score F η = XY.window η F + XY.Square.checkerWindow η F := by
  rw [score,XY.window,XY.Square.checkerWindow,← add_div]
  congr 1
  rw [sum_coe_sort F (fun x => ∑ y : F, XY.Square.checkerCorr η x y),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_coe_sort F (XY.Square.checkerCorr η x),← sum_add_distrib]
  exact sum_congr rfl fun y _ => component_minimizer hm x y

theorem score_bound (h : Detection) (hF : F.Nonempty)
    (hm : XY.Square.Minimizes (1/2) 1 2 η) : 81/10000 ≤ score F η := by
  rw [score_minimizer hm]
  exact (detected_minimizer h hm).trans
    (add_le_add (XY.condensate_le hm.1 hF) (XY.Square.bz_window hm.1 F hF))

end Bilayer.Weak
