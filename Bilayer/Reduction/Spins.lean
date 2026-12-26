module

public import Bilayer.Pole.Ground
public import XXZ.DotsWorld

/-! The Pauli axes of XXZ.DotsSpins on both layers.  The sign is the
bipartite colour, including the layer displacement. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Dots (Dye direct third)
open Bilayer.Pole (Vertex)

variable {L : ℕ} {i j : Vertex L}

def color (n : ℕ) (p : Vertex n) := Bilayer.sublatticeSign p.2

theorem color_unit (n : ℕ) (p : Vertex n) : color n p * color n p = 1 := by
  cases p with | mk r s => cases s <;> norm_num [color,Bilayer.sublatticeSign]

open Dots.Dye

def spin (i : Vertex L) : Dye → Op (Vertex L)
  | x => (color L i : ℂ) • sx i
  | y => Complex.I • ((color L i : ℂ) • sy i)
  | z => sz i

theorem herm (i : Vertex L) (a) : (spin i a)ᴴ = spin i a := by
  cases a <;> simp [spin,xh,yh,zh,Complex.conj_I]

theorem cunit (i : Vertex L) : (color L i : ℂ) * (color L i : ℂ) = 1 := by
  rw [← Complex.ofReal_mul,color_unit,Complex.ofReal_one]

theorem sq (i : Vertex L) (a) : spin i a * spin i a = 1 := by
  cases a
  · rw [spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,cunit,one_smul,xx]
  · rw [spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul (color L i : ℂ),cunit,one_smul,yy,neg_one_smul,neg_neg]
  · exact zz i

theorem times (i : Vertex L) (a b) (hab : a ≠ b) : spin i a * spin i b =
    (if direct a b then Complex.I else -Complex.I) • spin i (third a b) := by
  cases a <;> cases b <;> try contradiction
  all_goals simp only [spin,third,direct,ite_true,Bool.false_eq_true,ite_false,
    Matrix.smul_mul,Matrix.mul_smul,Pulse.Iso.xy,Pulse.Iso.yx,xz,zx,yz,zy,smul_neg,neg_smul]
  · rw [smul_smul (color L i : ℂ),cunit,one_smul]
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  · rw [smul_comm (color L i : ℂ) Complex.I,smul_smul (color L i : ℂ),cunit,one_smul]
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem separate (h : i ≠ j) (a b) : Commute (spin i a) (spin j b) := by
  cases a <;> cases b
  · exact ((xs h).smul_left _).smul_right _
  · exact (((xc h).smul_left _).smul_right _).smul_right _
  · exact (xf h).smul_left _
  · exact ((((xc h.symm).symm).smul_right _).smul_left _).smul_left _
  · exact ((((ys h).smul_left _).smul_left _).smul_right _).smul_right _
  · exact ((yf h).smul_left _).smul_left _
  · exact (xf h.symm).symm.smul_right _
  · exact ((yf h.symm).symm.smul_right _).smul_right _
  · exact zs h

def pair (i j : Vertex L) := spin i x * spin j x + spin i y * spin j y + spin i z * spin j z

theorem formula (i j : Vertex L) :
    pair i j = ((color L i : ℂ)*(color L j : ℂ)) • (sx i * sx j - sy i * sy j) +
      sz i * sz j := by
  simp only [pair,spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_assoc]
  rw [mul_right_comm Complex.I (color L j : ℂ),Complex.I_mul_I]
  module

theorem pair_joint (h : i.2 ≠ j.2) :
    Bilayer.Pole.joint i j = ((1:ℂ)/4) • (pair i j - 1) := by
  have e : i ≠ j := fun he => h (congrArg Prod.snd he)
  have hh : color L j = -color L i := by
    unfold color Bilayer.sublatticeSign
    cases hi : i.2 <;> cases hj : j.2 <;> simp_all
  rw [Bilayer.Pole.joint,Instrument.centered_piece _ _ e,formula,hh,
    Complex.ofReal_neg,mul_neg,cunit]
  simp only [Instrument.spinX,Instrument.skewY,spinZ,sx,sy,sz_eq,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one, ← Complex.coe_smul]
  push_cast
  module

end XY.Square.Layers
