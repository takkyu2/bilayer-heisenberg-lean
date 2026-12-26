module

public import Bilayer.Isolated.Limit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

/-! # Exact relative factors for the two spatial averages -/

variable {ω : State} {η : XY.State}

theorem Matches.axis (h : Matches ω η) (F : Finset Cell) :
    XY.Square.checkerWindow η F = 2 * moment ω F := by
  rw [XY.Square.checkerWindow,moment,← mul_div_assoc]
  congr 1
  rw [sum_coe_sort F (fun x => ∑ y : F, XY.Square.checkerCorr η x y),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_coe_sort F (XY.Square.checkerCorr η x),mul_sum]
  exact sum_congr rfl fun y _ => (h x y).1

theorem Matches.plane (h : Matches ω η) (F : Finset Cell) :
    XY.window η F = 4 * moment ω F := by
  simp only [XY.window,moment,(h _ _).2,← mul_div_assoc,mul_sum]

theorem Matches.averages (h : Matches ω η) (hw : Bulk 0 ω) (ht : XY.TI η) :
    XY.condensate η = 4 * bragg ω ∧ XY.Square.bz η = 2 * bragg ω := by
  constructor
  · apply le_antisymm
    · rw [← div_le_iff₀' (by norm_num : (4:ℝ) > 0)]
      apply le_bragg
      intro F hF
      rw [div_le_iff₀' (by norm_num : (4:ℝ) > 0),← h.plane]
      exact XY.condensate_le ht hF
    refine le_csInf ?_ ?_
    · exact ⟨XY.window η {0},{0},singleton_nonempty _,rfl⟩
    rintro _ ⟨F,hF,rfl⟩
    rw [h.plane]
    exact mul_le_mul_of_nonneg_left (bragg_le_moment hw hF) (by norm_num)
  apply le_antisymm
  · rw [← div_le_iff₀' (by norm_num : (2:ℝ) > 0)]
    apply le_bragg
    intro F hF
    rw [div_le_iff₀' (by norm_num : (2:ℝ) > 0),← h.axis]
    exact XY.Square.bz_window ht F hF
  refine le_csInf ?_ ?_
  · exact ⟨XY.Square.checkerWindow η {0},{0},singleton_nonempty _,rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  rw [h.axis]
  exact mul_le_mul_of_nonneg_left (bragg_le_moment hw hF) (by norm_num)

theorem reduce_zero (hw : Bulk 0 ω) :
    ∃ η, XY.Square.Minimizes (1/2) 1 2 η ∧ XY.condensate η = 4 * bragg ω ∧
      XY.Square.bz η = 2 * bragg ω := by
  obtain ⟨η,he,hm⟩ := realizes hw
  have ht := XY.Square.bulk_minimizes (by norm_num) he
  exact ⟨η,ht,hm.averages hw ht.1⟩

end Bilayer.Isolated
