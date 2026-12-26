module

public import Bilayer.Ladder.Twist
public import Bilayer.Isolated.Energy

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


open Isolated XY.Square.Mirror

theorem bond_eq {P : Period} {X : Type} [Fintype X] (e : Site P ≃ X)
    (u : Wave P) (i j : Site P) (hs : sublatticeSign i.2 * sublatticeSign j.2 = -1) :
    -4 * bare (1/2) 1 (convertWave e u) (e i) (e j) =
      mass u - 2 * swapCost u i j := by
  have h := edge_eq e u i j hs
  rw [edgeValue,Isolated.diagonal,mass_eq] at h
  simp only [bare,XY.Square.spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,XY.ev_sub,XY.ev_smul,XY.ev_one,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,mass_eq]
  unfold both hopping at h
  linarith

def isotropic : Weights := coef (1/2) 1
def spinFrame := frame (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one

theorem rotate {P : Period} {X : Type} [Fintype X] (e : Site P ≃ X) (ψ : XY.Wave X) :
    ∃ u : Wave P, mass u = XY.mass ψ ∧
      ∀ i j : Site P, sublatticeSign i.2 * sublatticeSign j.2 = -1 →
        XY.Square.Bath.base spinFrame ψ (e i) (e j) =
          mass u - 2 * swapCost u i j := by
  let F := univ.filter fun x : X => (e.symm x).2
  obtain ⟨φ,hφ,ha⟩ := XY.Square.Bath.rotate_links F spinFrame
    (t:=1/2) (K:=1) rfl rfl rfl ψ
  obtain ⟨u,rfl⟩ := onto e φ
  refine ⟨u,(mass_eq _ _).symm.trans hφ,?_⟩
  intro i j hs
  rw [← bond_eq e u i j hs]
  symm
  apply ha
  simp only [F,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply]
  cases hi : i.2 <;> cases hj : j.2 <;> rw [hi,hj] at hs <;> norm_num [sublatticeSign] at hs <;> simp

end Bilayer.Ladder
