module

public import Bilayer.Ladder.Coord

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


def amount (m : ℕ) [NeZero m] (g : ℝ) (F : ArraySite m → ArraySite m → ℝ) :=
  (∑ h, ∑ p, g * F (h,slot p false) (h,slot p true)) +
  (∑ h, ∑ p, ∑ b, F (h,slot p b) (h,slot (Film.next p) b)) +
    ∑ h, ∑ a, F (h,a) (Film.next h,a)

theorem by_site (f : Fin (side n) × Fin (side n) → ℝ) :
    (∑ r : Rung n, f (coords n r)) = ∑ h, ∑ p, f (h,p) :=
  ((coords n).sum_comp _).trans (Fintype.sum_prod_type _)

theorem amount_eq {g : ℝ} (hg : 0 ≤ g) (hn : 0 < n)
    {F : ArraySite (side n) → ArraySite (side n) → ℝ}
    {H : Site (box n g) → Site (box n g) → ℝ}
    (hH : ∀ i j, H i j = H j i)
    (he : ∀ i j, sublatticeSign i.2 * sublatticeSign j.2 = -1 →
      F (place n g i) (place n g j) = H i j) :
    amount (side n) g F = bonds (box n g) H := by
  have hr (r : Rung n) :
      H (r,false) (r,true) =
        F ((coords n r).1, slot (coords n r).2 false)
          ((coords n r).1, slot (coords n r).2 true) := by
    rw [← place_layer g,← place_layer g,he]
    · simp only [layerSite,Equiv.coe_fn_mk]
      cases shade r <;> simp [hH (r,true) (r,false)]
    simp only [layerSite,Equiv.coe_fn_mk]
    cases shade r <;> norm_num [sublatticeSign]
  have hv (r v : Rung n) (h : tone n v = 1) :
      layerBond n g H r (r+v) = ∑ b, F ((coords n r).1, slot (coords n r).2 b)
        ((coords n (r+v)).1, slot (coords n (r+v)).2 b) := by
    refine sum_congr rfl fun b _ => ?_
    rw [← place_layer g,← place_layer g,he]
    simp only [layerSite,Equiv.coe_fn_mk,change_shade h]
    cases shade r <;> cases b <;> norm_num [sublatticeSign]
  rw [box_bonds hg hH,show cost n = 1 by simp [cost,hn.ne'],one_mul]
  simp_rw [hr,fun r => hv r _ (tone_ex n),fun r => hv r _ (tone_ey n),shift_x,shift_y]
  rw [by_site (fun z => F (z.1,slot z.2 false) (z.1,slot z.2 true)),
    by_site (fun z => ∑ b, F (z.1,slot z.2 b) (Film.next z.1,slot z.2 b)),
    by_site (fun z => ∑ b, F (z.1,slot z.2 b) (z.1,slot (Film.next z.2) b))]
  simp only [amount,Finset.mul_sum,fun h => slots (fun a => F (h,a) (Film.next h,a))]
  ring

end Bilayer.Ladder
