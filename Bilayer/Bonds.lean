module
public import Bilayer.Geometry

/-! Identification of the oriented sublattice sum with physical unoriented bonds. -/
@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate

namespace Bilayer

variable {n : ℕ} {g : ℝ} {P : Period}

def bonds (P : Period) (F : Site P → Site P → ℝ) : ℝ :=
  ∑ r : Cells P, ∑ d : Fin 5, P.w d * F (r,false) (r - q P (step P d),true)

def swapCost (u : Wave P) (i j : Site P) : ℝ :=
  ∑ σ, (conj (u σ) * u (σ ∘ Equiv.swap i j)).re

theorem swapCost_symm (u : Wave P) (i j : Site P) : swapCost u i j = swapCost u j i := by
  simp only [swapCost, Equiv.swap_comm j i]

theorem energy_eq_bonds (u : Wave P) : energy P u = bonds P (swapCost u) := rfl

def layerBond (n : ℕ) (g : ℝ) (F : Site (box n g) → Site (box n g) → ℝ)
    (x y : Rung n) : ℝ :=
  ∑ ℓ : Bool, F (layerSite n g (x,ℓ)) (layerSite n g (y,ℓ))

theorem change_shade {v : Rung n} (hv : tone n v = 1) (r : Rung n) :
    shade (r+v) = !shade r := by
  unfold shade
  rw [map_add,hv]
  have h : ∀ z : ZMod 2, decide (z+1 ≠ 0) = !decide (z ≠ 0) := by decide
  exact h _

theorem layerBond_adj (F : Site (box n g) → Site (box n g) → ℝ)
    {v : Rung n} (hv : tone n v = 1) (r : Rung n) :
    layerBond n g F r (r+v) = F (r,false) (r+v,true) + F (r,true) (r+v,false) := by
  rw [layerBond,Fintype.sum_bool]
  simp only [layerSite, Equiv.coe_fn_mk,change_shade hv]
  cases shade r <;> simp [add_comm]

theorem layerBond_sum {F : Site (box n g) → Site (box n g) → ℝ}
    (hF : ∀ i j, F i j = F j i) {v : Rung n} (hv : tone n v = 1) :
    ∑ r, layerBond n g F r (r+v) =
      (∑ r : Rung n, F (r,false) (r+v,true)) + ∑ r : Rung n, F (r,false) (r-v,true) := by
  simp_rw [layerBond_adj F hv]
  rw [sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun r => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  exact hF _ _

theorem box_step_3 (n : ℕ) (g : ℝ) :
    q (box n g) (step (box n g) 3) = -ex n := by
  exact map_neg (wrap n) (1,0)

theorem box_step_4 (n : ℕ) (g : ℝ) :
    q (box n g) (step (box n g) 4) = -ey n := by
  exact map_neg (wrap n) (0,1)

/-- Both layers couple to the same two primitive directions. -/
theorem box_bonds (hg : 0 ≤ g) {F : Site (box n g) → Site (box n g) → ℝ}
    (hF : ∀ i j, F i j = F j i) :
    bonds (box n g) F =
      g * (∑ r : Rung n, F (r,false) (r,true)) +
      cost n * ((∑ r, layerBond n g F r (r+ex n)) + ∑ r, layerBond n g F r (r+ey n)) := by
  rw [layerBond_sum hF (tone_ex n), layerBond_sum hF (tone_ey n)]
  change (∑ r : Rung n, ∑ d : Fin 5, (box n g).w d *
    F (r,false) (r - (show Rung n from q (box n g) (step (box n g) d)),true)) = _
  simp only [Fin.sum_univ_five, box_step_3, box_step_4,
    show (show Rung n from q (box n g) (step (box n g) 0)) = 0 from map_zero (wrap n),
    show (show Rung n from q (box n g) (step (box n g) 1)) = ex n from rfl,
    show (show Rung n from q (box n g) (step (box n g) 2)) = ey n from rfl,
    sub_zero, sub_neg_eq_add, sum_add_distrib, ← mul_sum,
    show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = cost n from rfl, show (box n g).w 2 = cost n from rfl,
    show (box n g).w 3 = cost n from rfl, show (box n g).w 4 = cost n from rfl]
  rw [mul_add, mul_add, mul_add]
  abel

def lattice (n : ℕ) (d : Bool) : Rung n := if d then ey n else ex n

theorem tone_lattice (n : ℕ) (d : Bool) : tone n (lattice n d) = 1 := by
  cases d <;> simp [lattice]

theorem lattice_ne_zero (n : ℕ) (d : Bool) : lattice n d ≠ 0 := by
  intro h
  have ht := tone_lattice n d
  rw [h, map_zero] at ht
  exact zero_ne_one ht

theorem two_eq_iff (n : ℕ) (d : Bool) :
    lattice n d + lattice n d = 0 ↔ n = 0 := by
  have hh : (1 : Coord n) + 1 = 0 ↔ n = 0 := by
    rw [one_add_one_eq_two, show (2 : Coord n) = ((2:ℕ) : Coord n) by norm_num,
        ZMod.natCast_eq_zero_iff, side]
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · rintro rfl; decide
  cases d <;> simp [lattice,ex,ey,wrap,Prod.ext_iff,hh]

theorem lattice_distinct (n : ℕ) : ex n ≠ ey n ∧ ex n ≠ -ey n := by
  have ht : (1 : Coord n) ≠ 0 := by
    intro e
    have ht := congrArg (modTwo n) e
    simp at ht
  simp [ex,ey,wrap,Prod.ext_iff,ht]

/-- Distinct unoriented positive bonds at side at least four. -/
theorem edge_unique (hn : 0 < n) (r s : Rung n) (a b : Bool)
    (he : (r = s ∧ r+lattice n a = s+lattice n b) ∨
          (r = s+lattice n b ∧ r+lattice n a = s)) : r = s ∧ a = b := by
  have diff : ∀ d e : Bool, lattice n d = lattice n e → d = e := by
    intro d e
    cases d <;> cases e
    · simp
    · exact fun h => ((lattice_distinct n).1 h).elim
    · exact fun h => ((lattice_distinct n).1 h.symm).elim
    · simp
  rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ⟨rfl,diff _ _ (add_left_cancel h)⟩
  rw [add_assoc, add_eq_left] at h
  exfalso
  by_cases hh : b = a
  · rw [hh,two_eq_iff] at h
    omega
  cases b <;> cases a
  · contradiction
  · exact (lattice_distinct n).2 (eq_neg_of_add_eq_zero_left h)
  · exact (lattice_distinct n).2 (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h))
  · contradiction

theorem side_two (d : Bool) (r : Rung 0) :
    r + lattice 0 d ≠ r ∧ r + lattice 0 d + lattice 0 d = r ∧ cost 0 + cost 0 = 1 := by
  rw [add_assoc,(two_eq_iff 0 d).2 rfl,add_zero]
  exact ⟨fun h => lattice_ne_zero _ _ (add_eq_left.mp h), rfl, by norm_num [cost]⟩

end Bilayer
