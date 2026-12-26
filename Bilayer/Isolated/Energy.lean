module

public import Bilayer.Isolated.Hopping

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]

/-! # The half-filled XXZ Hamiltonian in spin units -/

def edgeValue (ψ : XY.Wave X) (x y : X) :=
  diagonal ψ x y - hopping ψ x y - XY.mass ψ / 4

theorem directed (ψ : XY.Wave (XY.Site L)) (v : XY.Site L) :
    (∑ x, (both ψ x (x+v) - hopping ψ x (x+v) - hopping ψ x x)) =
      ∑ x, edgeValue ψ x (x+v) := by
  have h : (∑ x, hopping ψ (x+v) (x+v)) = ∑ x, hopping ψ x x :=
    Equiv.sum_comp (Equiv.addRight v) (fun x => hopping ψ x x)
  simp only [edgeValue,diagonal,sum_sub_distrib,← sum_div,sum_add_distrib,h]
  ring

def edges (ψ : XY.Wave (XY.Site L)) (v : XY.Site L) := ∑ x, edgeValue ψ x (x+v)

theorem at_site (ψ : XY.Wave (XY.Site L)) (x : XY.Site L) :
    (XY.ev ψ ((-((1/2:ℝ):ℂ)) • (∑ a, (XY.bond L x a + (XY.bond L x a)ᴴ))
      - ((2:ℝ):ℂ) • XY.hop x x)).re +
        (XY.ev ψ (∑ a, XY.Square.densityBond L x a)).re =
    ∑ a, (both ψ x (x+XY.project L (XY.step a)) -
      hopping ψ x (x+XY.project L (XY.step a)) - hopping ψ x x) := by
  simp only [Fintype.sum_bool,XY.ev_sub,XY.ev_smul,XY.ev_add,XY.ev_adjoint,
    XY.bond,XY.Square.densityBond,hopping,both,Complex.sub_re,Complex.add_re,
    Complex.conj_re,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
  ring

theorem energy_eq (ψ : XY.Wave (XY.Site L)) :
    XY.Square.energy (1/2) 1 2 L ψ =
      edges ψ (XY.project L (1,0)) + edges ψ (XY.project L (0,1)) := by
  rw [XY.Square.energy,XY.Square.hamiltonian,Complex.ofReal_one,one_smul,
    XY.ev_add,Complex.add_re,XY.Square.interaction,XY.ev_sum,XY.ev_sum,
    Complex.re_sum,Complex.re_sum,← sum_add_distrib]
  simp_rw [at_site]
  rw [sum_comm,Fintype.sum_bool,directed,directed,add_comm]
  rfl

theorem edge_eq (e : Site P ≃ X) (u : Wave P) (i j : Site P)
    (hs : sublatticeSign i.2 * sublatticeSign j.2 = -1) :
    edgeValue (convertWave e u) (e i) (e j) = swapCost u i j / 2 - mass u / 2 := by
  have hij : i ≠ j := by
    rintro rfl
    cases h : i.2 <;> norm_num [sublatticeSign,h] at hs
  have he := hopping_convert e u hij
  rw [hs] at he
  rw [edgeValue,diagonal_convert,mass_eq]
  linarith

end Bilayer.Isolated
