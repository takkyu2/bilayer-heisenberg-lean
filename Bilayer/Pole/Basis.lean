module

public import Bilayer.Pole.Wall
public import Bilayer.Isolated.Energy

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole

open RP Isolated XY.Square XY.Square.Mirror XY.Square.Instrument
open XY (hop ev ev_one ev_sum ev_sub ev_smul ev_add ev_adjoint hop_adj Op)

variable {n : ℕ} {g : ℝ}

/-! The cut Hamiltonian has one scalar shift per bond and uses physical
spin normalization.  The Marshall sign changes only the hopping term. -/

theorem term_adj (e : Bond n) : (term e)ᴴ = term e := by
  rw [term, joint_symm (firstSite e)]
  conv_rhs => rw [joint_symm]
  simp only [joint,Poles.center,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul,hop_adj,spin_adjoint,Matrix.conjTranspose_one,Complex.star_def,
    map_neg,Complex.conj_ofReal]

theorem hermitian (n : ℕ) (g : ℝ) : (operator n g).IsHermitian := by
  simp only [Matrix.IsHermitian,operator,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,term_adj]

def changeBasis (g : ℝ) (u : Wave (box n g)) : XY.Wave (Vertex n) :=
  convertWave (P:=box n g) (Equiv.refl (Vertex n)) u

theorem norm_eq (u : Wave (box n g)) : XY.mass (changeBasis g u) = mass u :=
  mass_eq _ _

theorem surj (n : ℕ) (g : ℝ) : Function.Surjective (changeBasis (n:=n) g) :=
  onto _

theorem spin_value (v : XY.Wave (Vertex n)) (i j : Vertex n) :
    (ev v (spinZ i * spinZ j)).re = diagonal v i j := by
  simp only [spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,ev_sub,ev_smul,ev_one,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,diagonal,both,hopping]
  ring

theorem joint_value (v : XY.Wave (Vertex n)) (i j : Vertex n) :
    (ev v (joint i j)).re = bare (1/2) 1 v i j - XY.mass v/4 := by
  have hh : (ev v (hop j i)).re = (ev v (hop i j)).re := by
    rw [← hop_adj,ev_adjoint,Complex.conj_re]
  simp only [joint,Poles.center,ev_add,ev_smul,ev_one,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_im,Complex.neg_re,hh,bare]
  ring

theorem term_value (u : Wave (box n g)) (e : Bond n) :
    (ev (changeBasis g u) (term e)).re =
      swapCost (P:=box n g) u (firstSite e) (lastSite e)/2 - mass u/2 := by
  have h := edge_eq (P:=box n g) (Equiv.refl (Vertex n)) u (firstSite e) (lastSite e)
    (by norm_num [firstSite,lastSite,sublatticeSign])
  rw [term,joint_value,bare,spin_value,← h]
  simp only [edgeValue,hopping,changeBasis]
  ring!

def expectation (g : ℝ) (v : XY.Wave (Vertex n)) := (ev v (operator n g)).re

theorem expand (g : ℝ) (v : XY.Wave (Vertex n)) :
    expectation g v = ∑ e : Bond n, amount g e * (ev v (term e)).re := by
  simp only [expectation,operator,ev_sum,Complex.re_sum,ev_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem energy_eq (u : Wave (box n g)) :
    expectation g (changeBasis g u) =
      energy (box n g) u / 2 - weight (box n g) * mass u / 2 := by
  rw [expand,Fintype.sum_prod_type,energy_eq_bonds,bonds,weight,sum_div,sum_mul,sum_div,
    ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_div,sum_mul,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [term_value,step_eq]
  simp only [firstSite,lastSite,amount]
  ring!

end Bilayer.Pole
