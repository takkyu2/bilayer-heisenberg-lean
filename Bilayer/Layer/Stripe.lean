module

public import Bilayer.Layer.Spatial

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

theorem observe_wave {F : ℝ → ℝ} (hs : ∀ p, I (flipM p) F = I p F) (z : Cell) :
    observe I F z = (∑ p, wave z p * I p F)/(Fintype.card (Mode n):ℝ) := by
  rw [observe,expect_eq_sum_div_card,card_univ,
    pair_sum (wave z) (fun p => I p F) hs]
  rfl

def shiftedPoint (k : ℕ) (v : CellIndex) : CellIndex := (k+v.1,v.2)

def entry (k : ℕ) (b : Bool) (i j : CellIndex) (p : Mode n) :=
  harmonic (stratum p.2 p.1.1) ((shiftedPoint k i).1+(shiftedPoint k j).1+1) *
    pairWave b i.2 j.2 (stratum p.2 p.1.2)

theorem stripe_wave (k : ℕ) (b : Bool) (i j : CellIndex) (p : Mode n) :
    stripe k b (fun z => wave z p) i j = entry k b i j p := by
  have ha : (1 + 2*(k:ℤ) + i.1 + j.1).natAbs = (k+i.1)+(k+j.1)+1 := by omega
  have hb : ((i.2:ℤ)-j.2).natAbs = separation i.2 j.2 := by unfold separation; omega
  have hc : ((i.2:ℤ)+j.2).natAbs = i.2+j.2 := by omega
  simp only [stripe,wave,entry,ha,hb,hc,shiftedPoint,pairWave,XY.Square.Bands.phase]
  ring

theorem stripe_observe {F : ℝ → ℝ} (hs : ∀ p, I (flipM p) F = I p F)
    (k : ℕ) (b : Bool) (i j : CellIndex) :
    stripe k b (observe I F) i j =
    (∑ p, entry k b i j p * I p F)/(Fintype.card (Mode n):ℝ) := by
  simp only [← stripe_wave,stripe,observe_wave hs,div_mul_eq_mul_div,add_mul,
    mul_assoc,← sum_div,sum_add_distrib,← mul_sum]
  ring

variable {ι : Type} [Fintype ι]

theorem row_observe {F : ℝ → ℝ} (hs : ∀ p, I (flipM p) F = I p F)
    (k : ℕ) (b : Bool) (r : ι → CellIndex) (f : ι → ℝ) :
    rowForm k b r f (observe I F) =
      (∑ p, surface b (fun i => shiftedPoint k (r i)) f
        (stratum p.2 p.1.1) (stratum p.2 p.1.2) * I p F)/(Fintype.card (Mode n):ℝ) := by
  simp only [rowForm,XY.Square.Bands.form,stripe_observe hs,← mul_div_assoc,← sum_div,
    surface,mul_sum,sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  unfold entry
  simp only [mul_assoc]
  rfl

end Bilayer.Layer
