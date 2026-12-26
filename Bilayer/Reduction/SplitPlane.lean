module

public import Bilayer.Reduction.Deriv

/-! Sum the two physical layers at zero coupling, retaining each unoriented edge once. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (joint_symm operator firstSite lastSite)
open Bilayer (Rung shade lattice ex ey)
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


def planes (r : Rung n) (d : Bool) : Op (Vertex n) :=
  Bilayer.Pole.joint (lower r) (lower (r+lattice n d)) + Bilayer.Pole.joint (upper r) (upper (r+lattice n d))

theorem align (r : Rung n) (d : Bool) :
    planes r d =
      Bilayer.Pole.joint (r,false) (r+lattice n d,true) + Bilayer.Pole.joint (r,true) (r+lattice n d,false) := by
  simp only [planes,lower,upper,Bilayer.change_shade (Bilayer.tone_lattice _ _)]
  cases Bilayer.shade r <;> simp [add_comm]

theorem realign (n : ℕ) (d : Bool) :
    ∑ r : Rung n, planes r d =
      (∑ r : Rung n, Bilayer.Pole.joint (r,false) (r+lattice n d,true)) +
      ∑ r : Rung n, Bilayer.Pole.joint (r,false) (r-lattice n d,true) := by
  simp_rw [align]
  rw [sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (lattice n d)) _ _ fun r => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  exact Bilayer.Pole.joint_symm _ _

theorem split_zero (hn : 0 < n) :
    operator n 0 = ∑ e : Rung n × Bool, planes e.1 e.2 := by
  have h1 : Bilayer.RP.displacement n 1 = ex n := (Bilayer.RP.step_eq n 0 1).symm
  have h2 : Bilayer.RP.displacement n 2 = ey n := (Bilayer.RP.step_eq n 0 2).symm
  have h3 := (Bilayer.RP.step_eq n 0 3).symm.trans (Bilayer.box_step_3 n 0)
  have h4 := (Bilayer.RP.step_eq n 0 4).symm.trans (Bilayer.box_step_4 n 0)
  rw [operator,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  have hw : (Bilayer.box n 0).w = ![0,1,1,1,1] := by
    funext k; fin_cases k <;> simp [Bilayer.box,Bilayer.cost,hn.ne']
  simp only [Bilayer.Pole.amount,hw,Fin.sum_univ_five,Fintype.sum_bool,
    Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_one,Complex.ofReal_zero,zero_smul,one_smul,zero_add,
    Bilayer.Pole.term,firstSite,lastSite,h1,h2,h3,h4,sub_neg_eq_add,
    sum_add_distrib,realign,lattice,ite_true,Bool.false_eq_true,ite_false]
  norm_num; abel

end Sheet
end XY.Square.Layers
