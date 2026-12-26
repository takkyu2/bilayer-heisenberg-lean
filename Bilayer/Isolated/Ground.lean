module

public import Bilayer.Isolated.Sites

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]

/-! # One layer in the L+3 square library -/

def liftWave (h : side n = L+3) (u : Wave (plane n)) := convertWave (sites h) u

def sums (u : Wave (plane n)) (v : Rung n) :=
  ∑ r, swapCost u (index n r) (index n (r+v))

theorem projected_sum (h : side n = L+3) (u : Wave (plane n))
    {v : Cell} (hv : XY.Square.stagger v = -1) :
    edges (liftWave h u) (XY.project L v) =
      sums u (wrap n v) / 2 - Fintype.card (Rung n) * (mass u / 2) := by
  rw [edges,liftWave,sums,sum_div,← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib]
  symm
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (transport h).toEquiv _ _ ?_
  intro r
  have he := edge_eq (sites h) u _ _ (edge_sign hv r)
  rw [sites_index,sites_index,map_add,show transport h (wrap n v) = XY.project L v from
    transport_cast h v] at he
  exact he.symm

theorem scale_identity (h : side n = L+3) (u : Wave (plane n)) :
    XY.Square.energy (1/2) 1 2 L (liftWave h u) =
      energy (plane n) u / 2 - Fintype.card (Rung n) * mass u := by
  have h0 : cost n = 1 := by
    have : n ≠ 0 := by unfold side at h; omega
    exact ite_eq_right this
  let G := fun x y => swapCost u (index n x) (index n y)
  have hp := plane_bonds G (fun _ _ => swapCost_symm _ _ _)
  simp only [G,index_pos,h0,one_mul] at hp
  change energy (plane n) u = sums u (wrap n (1,0)) + sums u (wrap n (0,1)) at hp
  rw [energy_eq,projected_sum h u (v:=(1,0)) (by norm_num [XY.Square.stagger]),
    projected_sum h u (v:=(0,1)) (by norm_num [XY.Square.stagger]),hp]
  ring

theorem ground (h : side n = L+3) {u : Wave (plane n)} (hu : Ground (plane n) u) :
    XY.Square.Ground (1/2) 1 2 L (liftWave h u) := by
  refine ⟨(mass_eq _ _).trans hu.1,?_⟩
  intro ψ hψ
  obtain ⟨v,rfl⟩ := onto (sites h) ψ
  rw [mass_eq] at hψ
  change _ ≤ XY.Square.energy _ _ _ _ (liftWave h v)
  rw [scale_identity,scale_identity,hu.1,hψ]
  linarith [hu.2 v hψ]

end Bilayer.Isolated
