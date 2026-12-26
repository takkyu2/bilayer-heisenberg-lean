module
public import Bilayer.Bonds

/-! Decoupling at g = 0, including the wrap-around edges at side two. -/
@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate

namespace Bilayer

variable {n : ℕ}

theorem split_rungs (f : Rung n → ℝ) (v : Rung n) (hv : tone n v = 1) :
    ∑ r, f r = ∑ a : Black n, (f a.val + f (a.val + v)) := by
  let s : Black n := ⟨ex n - v, by rw [AddMonoidHom.mem_ker, map_sub,tone_ex,hv,sub_self]⟩
  rw [← Equiv.sum_comp (planeEquiv n) f]
  change (∑ i : Black n × Bool, f (planePos n i)) = _
  rw [Fintype.sum_prod_type, sum_add_distrib]
  simp only [Fintype.sum_bool, planePos, offset, ite_true, Bool.false_eq_true, ite_false, add_zero,
    sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun a => ?_
  change f (a.val + ex n) = f (a.val + (ex n - v) + v)
  rw [add_assoc, sub_add_cancel]

theorem split_axis (G : Rung n → Rung n → ℝ) (hG : ∀ x y, G x y = G y x)
    (v : Rung n) (hv : tone n v = 1) :
    ∑ r, G r (r+v) = ∑ a : Black n, (G a.val (a.val+v) + G a.val (a.val-v)) := by
  have hn : tone n (-v) = 1 := by rw [map_neg,hv]; decide
  rw [split_rungs _ (-v) hn]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_eq_add_neg,sub_add_cancel,hG (a.val-v)]

theorem plane_bonds (G : Rung n → Rung n → ℝ) (hG : ∀ x y, G x y = G y x) :
    bonds (plane n) (fun i j => G (planePos n i) (planePos n j)) =
      cost n * ((∑ r, G r (r+ex n)) + ∑ r, G r (r+ey n)) := by
  rw [split_axis G hG _ (tone_ex _),split_axis G hG _ (tone_ey _),← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have p0 : (diag n (0,0)).val = 0 := by
    change (diag n 0).val = 0
    rw [map_zero]; rfl
  have p1 : (diag n (1,0)).val = ex n + ey n := by
    change wrap n _ = wrap n _ + wrap n _
    rw [← map_add]; congr 1
  have p2 : (diag n (0,1)).val = ex n - ey n := by
    change wrap n _ = wrap n _ - wrap n _
    rw [← map_sub]; congr 1
  have p3 : (diag n (1,1)).val = ex n + ex n := by
    change wrap n _ = wrap n _ + wrap n _
    rw [← map_add]; congr 1
  simp only [Fin.sum_univ_five,
    show (plane n).w 0 = cost n from rfl, show (plane n).w 1 = cost n from rfl,
    show (plane n).w 2 = cost n from rfl, show (plane n).w 3 = cost n from rfl,
    show (plane n).w 4 = 0 from rfl, zero_mul, add_zero]
  let x : Rung n := (show Black n from a).val
  rw [show planePos n (a,false) = x from add_zero x]
  change cost n * G x (x-(diag n (0,0)).val + ex n) +
      cost n * G x (x-(diag n (1,0)).val + ex n) +
      cost n * G x (x-(diag n (0,1)).val + ex n) +
      cost n * G x (x-(diag n (1,1)).val + ex n) = _
  rw [p0,p1,p2,p3,sub_zero,
    show x-(ex n + ey n) + ex n = x - ey n by abel,
    show x-(ex n - ey n) + ex n = x + ey n by abel,
    show x-(ex n + ex n) + ex n = x - ex n by abel]
  simp only [mul_add]; abel

theorem decouple_bonds {F : Site (box n 0) → Site (box n 0) → ℝ} (hF : ∀ i j, F i j = F j i) :
    bonds (box n 0) F =
      ∑ ℓ : Bool, bonds (plane n) (fun i j => F (twoPlanes n (i,ℓ)) (twoPlanes n (j,ℓ))) := by
  rw [box_bonds le_rfl hF, zero_mul, zero_add, ← plane_bonds (layerBond n 0 F)
    (fun x y => sum_congr rfl fun ℓ _ => hF _ _)]
  unfold bonds
  simp only [layerBond, show ∀ i ℓ, layerSite n 0 (planePos n i,ℓ) = twoPlanes n (i,ℓ)
    from fun i ℓ => rfl, mul_sum]
  rw [sum_comm (s := (univ : Finset Bool))]
  exact sum_congr rfl fun _ _ => sum_comm

def restrictLayer (u : Config (box n 0)) (ℓ : Bool) : Config (plane n) :=
  fun i => u (twoPlanes n (i,ℓ))

def splitConfig (n : ℕ) : Config (box n 0) ≃ Config (plane n) × Config (plane n) where
  toFun σ := (restrictLayer σ false, restrictLayer σ true)
  invFun ab i := let z := (twoPlanes n).symm i
                 if z.2 then ab.2 z.1 else ab.1 z.1
  left_inv σ := by
    funext i
    obtain ⟨⟨j,b⟩,rfl⟩ := (twoPlanes n).surjective i
    cases b <;> simp [restrictLayer]
  right_inv ab := by
    ext <;> simp [restrictLayer]

def combine (x y : Config (plane n)) := (splitConfig n).symm (x,y)

theorem combine_apply (x y : Config (plane n)) (i : Site (plane n)) (ℓ : Bool) :
    combine x y (twoPlanes n (i,ℓ)) = if ℓ then y i else x i := by
  simp [combine, splitConfig]

theorem combine_swap (x y : Config (plane n)) (i j : Site (plane n)) (ℓ : Bool) :
    combine x y ∘ Equiv.swap (twoPlanes n (i,ℓ)) (twoPlanes n (j,ℓ)) =
      if ℓ then combine x (y ∘ Equiv.swap i j) else combine (x ∘ Equiv.swap i j) y := by
  funext z
  obtain ⟨⟨k,b⟩,rfl⟩ := (twoPlanes n).surjective z
  by_cases hi : k = i <;> by_cases hj : k = j <;> cases ℓ <;> cases b <;>
    simp only [Function.comp_apply, Equiv.swap_apply_def, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
      hi, hj, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, and_self, ite_true,
      ite_false, combine_apply] <;> simp_all [combine_apply]

def sliceL (u : Wave (box n 0)) (y : Config (plane n)) : Wave (plane n) :=
  fun x => u (combine x y)
def sliceR (u : Wave (box n 0)) (x : Config (plane n)) : Wave (plane n) :=
  fun y => u (combine x y)

theorem split_mass (u : Wave (box n 0)) :
    mass u = ∑ y, mass (sliceL u y) ∧ mass u = ∑ x, mass (sliceR u x) := by
  have hr : mass u = ∑ x, mass (sliceR u x) := by
    unfold mass
    rw [← Equiv.sum_comp (splitConfig n).symm (fun σ => ‖u σ‖ ^ 2),Fintype.sum_prod_type]
    rfl
  refine ⟨?_,hr⟩
  rw [hr]
  exact sum_comm

theorem decouple_energy (u : Wave (box n 0)) :
    energy (box n 0) u = (∑ y, energy (plane n) (sliceL u y)) +
      ∑ x, energy (plane n) (sliceR u x) := by
  rw [energy_eq_bonds,decouple_bonds (swapCost_symm _),Fintype.sum_bool,add_comm]
  have hb (i j : Site (plane n)) (ℓ : Bool) :
      swapCost u (twoPlanes n (i,ℓ)) (twoPlanes n (j,ℓ)) =
      if ℓ then ∑ x, swapCost (sliceR u x) i j else ∑ y, swapCost (sliceL u y) i j := by
    unfold swapCost
    rw [← Equiv.sum_comp (splitConfig n).symm
      (fun σ => (conj (u σ) * u (σ ∘ Equiv.swap (twoPlanes n (i,ℓ)) (twoPlanes n (j,ℓ)))).re),
      Fintype.sum_prod_type]
    change (∑ x, ∑ y, (conj (u (combine x y)) * u
      (combine x y ∘ Equiv.swap (twoPlanes n (i,ℓ)) (twoPlanes n (j,ℓ)))).re) = _
    cases ℓ <;> simp only [combine_swap,ite_true,Bool.false_eq_true,ite_false]
    · exact sum_comm
    · rfl
  simp only [energy_eq_bonds,bonds,hb,ite_true,Bool.false_eq_true,ite_false,mul_sum]
  congr 1
  · rw [sum_comm (s := (univ : Finset (Config (plane n))))]
    exact sum_congr rfl fun _ _ => sum_comm
  · rw [sum_comm (s := (univ : Finset (Config (plane n))))]
    exact sum_congr rfl fun _ _ => sum_comm

end Bilayer
