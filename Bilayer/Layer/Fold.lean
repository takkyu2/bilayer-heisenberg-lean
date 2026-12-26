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

theorem branch_perm (b : Bool) (f : Mode n → ℝ) :
    ∑ q : Rung n, f (branch q b) = ∑ q, f (q,b) := by
  cases b
  · rfl
  exact Equiv.sum_comp (Equiv.addRight (Resolution.corner n)) (fun q => f (q,true))

theorem branch_mean (f : Mode n → ℝ) :
    (𝔼 q : Rung n, (f (branch q false) + f (branch q true)) / 2) = 𝔼 p, f p := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sum_div,sum_add_distrib,
    branch_perm,branch_perm,card_univ,card_univ]
  change _ = (∑ p : Rung n × Bool, f p)/(Fintype.card (Rung n × Bool):ℝ)
  rw [Fintype.card_prod (Rung n) Bool,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm,Fintype.sum_bool]
  ring

theorem reflected_mean (I : Mode n → Rule) (F : ℝ → ℝ) (z : Cell) :
    (𝔼 p, cov z p * reflected I p F) = observe I F z := by
  have h := Equiv.sum_comp (mirrorX_invol n).toPerm (fun p => cov z p * I p F)
  simp only [Function.Involutive.coe_toPerm,cov_mirror] at h
  simp only [observe,expect_eq_sum_div_card,reflected_apply,← mul_div_assoc,mul_add,
    ← sum_div,sum_add_distrib,h]
  ring

theorem mean_grid (I : Mode n → Rule) (F : ℝ → ℝ) :
    observe I F = 𝔼 q : Rung n, average I q F •
      (fun z => XY.Square.Bands.basis z (angle q.1) (angle q.2)) := by
  funext z
  rw [← reflected_mean,← branch_mean]
  simp only [Finset.expect,Finset.sum_apply,Pi.smul_apply,
    cov_branch,angle_basis,average_apply,smul_eq_mul]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  ring

theorem charge_eq (P : Program) (I : Mode n → Rule) :
    charge P I = ∑ j, P j (observe I (channel j)) := by
  simp only [charge,XY.Square.Bands.readout,screen,mean_grid,Finset.expect,
    map_nnrat_smul,map_sum,map_smul,Finset.smul_sum,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_comm]

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

theorem charge_even {C : Chart} (hC : Quiet C)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) :
    charge (program C) I = evenPart C (input u) / Factor.unitPrice := by
  have hv (j : Slot) (hj : 3 ≤ j.val) : program C j (observe I (channel j)) = 0 := by
    simp [program,hC j.val hj]
  have he (j : Slot) (hj : j.val < 3) : observe I (channel j) = input u (2*j.val) := by
    rw [XY.Square.Bands.channel,ite_eq_left hj]
    exact observe_mono hI _
  rw [charge_eq,Fin.sum_univ_seven,hv 3 (by decide),hv 4 (by decide),hv 5 (by decide),
    hv 6 (by decide),add_zero,add_zero,add_zero,add_zero,evenPart,add_div,add_div,
    he 0 (by decide),he 1 (by decide),he 2 (by decide)]
  rfl

end Bilayer.Layer
