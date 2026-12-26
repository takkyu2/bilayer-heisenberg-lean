module

public import Bilayer.Order.Mixing
public import Bilayer.Order.Moments

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # Separate the two types of links in the angular bound -/

variable {d e v j : ℝ}

def mixedC (u : Wave P) (a : Site P) :=
  ∑ i : Fin 4, C u (nbr a 0) (nbr a i.succ)

def fullC (u : Wave P) (a : Site P) :=
  ∑ i, ∑ l, C u (nbr a i) (nbr a l)

theorem mixed_local (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (hf : Angular.Fits d e v j) (a : Site (box n g)) :
    0 ≤ fullC u a + (d-e-2)*mixedC u a +
      (d+e)*(∑ i : Fin 4, C u a (nbr a i.succ)) +
      v*C u a (nbr a 0) + (v-1)/4 - j/3 := by
  let r := nbr a 0
  let f := fun i : Fin 4 => nbr a i.succ
  have hi := nbr_inj (simple_box hn) a
  have ha (i) : a ≠ f i := nbr_ne _ _
  have hr (i) : r ≠ f i := hi.ne (Fin.succ_ne_zero i).symm
  have hb : Function.Injective f := hi.comp (Fin.succ_injective _)
  have hh := Angular.angular_explicit (nbr_ne a 0) ha hr hb hf u
  have h₁ (w y : Site (box n g)) (h : w ≠ y) :
      prodR u (dif w y u) = 1/2 - 6 * C u w y := by
    rw [dif_cost,hu.1,(isotropy hg hu h).2]
    ring
  have h₂ (i l : Fin 4) : prodR u (dif (f i) (f l) u) =
      1/2 - 6 * C u (f i) (f l) + if i = l then 1 else 0 := by
    by_cases he : i = l
    · subst l; rw [dif_self,prodR_zero,C_diag hu.1,ite_eq_left rfl]; norm_num
    rw [h₁ _ _ (hb.ne he),ite_eq_right he,add_zero]
  have h₃ (i : Fin 4) := h₁ _ _ (hr i)
  have h₄ (i : Fin 4) := h₁ _ _ (ha i)
  have hm : fullC u a = 1/4 + 2 * mixedC u a + ∑ i, ∑ l, C u (f i) (f l) := by
    rw [fullC,Fin.sum_univ_succ,Fin.sum_univ_succ,C_diag hu.1]
    simp only [Fin.sum_univ_succ (n:=4),C_symm u (nbr a (Fin.succ _)) (nbr a 0),
      sum_add_distrib,mixedC,f]
    ring
  change 0 ≤ 6 * prodR u u - prodR u (allPairs f u)/2 +
    ((d+e)/2)*(2*prodR u u-prodR u (spokes a f u)) +
    ((d-e)/2)*(2*prodR u u-prodR u (spokes r f u)) +
    (v-j)*prodR u u - v/2*prodR u (dif a r u) at hh
  simp only [prodR_self,hu.1,allPairs,spokes,prodR_sum,h₂,h₃,h₄,h₁ a r (nbr_ne a 0),
    sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at hh
  rw [hm]
  unfold mixedC
  unfold r f at hh
  unfold f
  linarith only [hh]

theorem cross_moment {u : Wave (box n g)} (hu : mass u = 1) :
    ∑ p, (4*zeta p*parityM p)*structureF u p = ∑ a, mixedC u a := by
  rw [unflip u (fun p => 4*zeta p*parityM p) (by intro p; rw [flip_zeta,flip_parity])]
  have h := sum_congr (s₁:=univ) rfl (fun d _ => shifted_sum u (hop_inv g d) rung_inv)
  rw [sum_comm] at h
  have hp (p : Mode n) : (∑ d, shifted u (hop g d) rung p) =
      (4*zeta p*parityM p)*intensity u p + intensity u p := by
    have he (d : Fin 5) : shifted u (hop g d) rung p =
        -parityM p * shifted u (hop g d) id p := by
      simp only [shifted,id_eq,kernel_rung]
      exact factor_shift u _ (fun i k => kernel p (hop g d i) k)
    simp only [he,← mul_sum,shifted_hopL,yVal]
    have hs : parityM p ^ 2 = 1 := by cases h : p.2 <;> simp [parityM,h,sublatticeSign]
    linear_combination intensity u p * hs
  simp only [hp,sum_add_distrib] at h
  rw [sum_comm (f:=fun d i => C u (hop g d i) (rung i))] at h
  have hl (i : Mode n) : ∑ d, C u (hop g d i) (rung i) = 1/4 + mixedC u i := by
    rw [Fin.sum_univ_succ]
    simp only [mixedC,hop,C_symm u _ (rung i)]
    erw [nbr_zero (g:=g) (n:=n) i,C_diag hu]
  have ht := unflip u (fun _ => 1) (fun _ => rfl)
  simp only [one_mul,zeroth hu] at ht
  simp only [hl,← ht] at h
  erw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] at h
  change _ + vol (box n g) / 4 = vol (box n g) / 4 + _ at h
  rw [add_comm] at h
  exact add_left_cancel h

def shapedW (d e b c k z s : ℝ) :=
  filterW b c k z s + (d-e-2) * (4*z*s)

theorem shaped_filter (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (hf : Angular.Fits d e v j) (b c k : ℝ) :
    vol (box n g) * ((4*(d+e)+4*b)*planeC u + (v+c)*rungC u +
      k/4 + (1-v)/4 + j/3) ≤
      ∑ p, shapedW d e b c k (zeta p) (parityM p) * structureF u p := by
  have h := sum_nonneg (s:=univ) (fun a _ => mixed_local hn hg hu hf a)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm (f:=fun a (i : Fin 4) => C u a (nbr a i.succ))] at h
  simp only [nbr_sum] at h
  rw [Fin.sum_univ_four] at h
  have he : ∑ a, fullC u a = vol (box n g) * second u :=
    (mul_div_cancel₀ _ (vol_pos _).ne').symm
  rw [he] at h
  simp only [shapedW,add_mul,mul_assoc (d-e-2),sum_add_distrib,filter_eq hu.1,
    ← mul_sum,cross_moment hu.1]
  unfold planeC horiz vert rungC vol at *
  norm_num at h ⊢
  linarith only [h]

end Bilayer.Order
