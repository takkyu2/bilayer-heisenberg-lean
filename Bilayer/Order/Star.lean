module

public import Bilayer.Order.Spokes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-- Star constraint on physical correlations. -/
theorem star (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (a : Site (box n g)) :
    0 ≤ 35/4 + 30 * (∑ i, C u a (nbr a i)) +
      3 * (∑ i, ∑ j, C u (nbr a i) (nbr a j)) := by
  have hi := nbr_inj (simple_box hn) a
  have h := spokes_lower (nbr_ne a) hi u
  have h₁ (i : Fin 5) : prodR u (dif a (nbr a i) u) = 1/2 - 6 * C u a (nbr a i) := by
    rw [dif_cost,hu.1,(isotropy hg hu (nbr_ne a i)).2]
    ring
  have h₂ (i j : Fin 5) : prodR u (dif (nbr a i) (nbr a j) u) =
      1/2 - 6 * C u (nbr a i) (nbr a j) + if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j; rw [dif_self,prodR_zero,C_diag hu.1,ite_eq_left rfl]; norm_num
    rw [dif_cost,hu.1,(isotropy hg hu (hi.ne he)).2,ite_eq_right he]
    ring
  simp only [prodR_self,hu.1,spokes,allPairs,prodR_sum,h₁,h₂,sum_add_distrib,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum] at h
  linarith

def dirC (u : Wave P) (d : Fin 5) : ℝ :=
  -2 * (∑ r : Cells P, C u (src (r,d)) (dst (r,d))) / vol P

def horiz (u : Wave P) : ℝ := (dirC u 1 + dirC u 3)/2
def vert (u : Wave P) : ℝ := (dirC u 2 + dirC u 4)/2
def planeC (u : Wave P) : ℝ := (horiz u + vert u)/2
def rungC (u : Wave P) : ℝ := dirC u 0
def second (u : Wave P) : ℝ :=
  (∑ a, ∑ i, ∑ j, C u (nbr a i) (nbr a j)) / vol P

theorem dirC_nn (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (d : Fin 5) : 0 ≤ dirC u d :=
  div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (sum_nonpos fun _ _ => corr_sign hg hu _)) (vol_pos _).le

theorem planeC_nn (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    0 ≤ planeC u :=
  div_nonneg (add_nonneg
    (div_nonneg (add_nonneg (dirC_nn hg hu 1) (dirC_nn hg hu 3)) (by norm_num))
    (div_nonneg (add_nonneg (dirC_nn hg hu 2) (dirC_nn hg hu 4)) (by norm_num))) (by norm_num)

theorem rungC_nn (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    0 ≤ rungC u := dirC_nn hg hu _

theorem dirC_vol (u : Wave P) (d : Fin 5) :
    vol P * dirC u d = -2 * (∑ r : Cells P, C u (src (r,d)) (dst (r,d))) :=
  mul_div_cancel₀ _ (vol_pos P).ne'

theorem nbr_sum (u : Wave P) (d : Fin 5) :
    (∑ a, C u a (nbr a d)) = -(vol P * dirC u d) := by
  rw [Fintype.sum_prod_type,dirC_vol]
  simp only [Fintype.sum_bool,nbr,incident,src,dst,ite_true,Bool.false_eq_true,ite_false,
    sum_add_distrib]
  have h : (∑ r : Cells P, C u (r,true) (r + q P (step P d),false)) =
      ∑ r : Cells P, C u (r,false) (r - q P (step P d),true) := by
    refine Fintype.sum_equiv (Equiv.addRight (q P (step P d))) _ _ fun r => ?_
    simp only [Equiv.coe_addRight,add_sub_cancel_right,C_symm u (r,true)]
  rw [h]
  ring

theorem avg_star (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    0 ≤ 35/4 - 30 * (4 * planeC u + rungC u) + 3 * second u := by
  have h := sum_nonneg (s:=univ) (fun a _ => star hn hg hu a)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm (f:=fun a i => C u a (nbr a i))] at h
  simp only [nbr_sum,Fin.sum_univ_five (f:=fun d => -(vol (box n g) * dirC u d))] at h
  apply nonneg_of_mul_nonneg_right _ (vol_pos (box n g))
  rw [mul_add,mul_comm _ (3 * _),mul_assoc,second,div_mul_cancel₀ _ (vol_pos _).ne']
  unfold planeC horiz vert rungC
  unfold vol at *
  linarith

theorem binding_dirs (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    binding u = (3/2) * ∑ d, (box n g).w d * dirC u d := by
  let P := box n g
  have hs (r : Cells P) (d : Fin 5) :
      swapCost u (r,false) (r - q P (step P d),true) =
        1/2 + 6 * C u (src (r,d)) (dst (r,d)) := (isotropy hg hu (across (r,d) (r,d))).2
  apply mul_left_cancel₀ (vol_pos (box n g)).ne'
  rw [binding_eq hu.1,energy_eq_bonds]
  change weight P / 4 - bonds P (swapCost u) / 2 = vol P * (3/2 * ∑ d, P.w d * dirC u d)
  rw [weight,bonds,mul_left_comm (vol P),mul_sum]
  simp only [mul_left_comm (vol P) (P.w _),dirC_vol,hs,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun r d => P.w d * (6 * C u (src (r,d)) (dst (r,d))))]
  simp only [← mul_sum,← mul_div_assoc,mul_one,← sum_div]
  simp only [mul_left_comm (P.w _) (6:ℝ),mul_left_comm (P.w _) (-2:ℝ),← mul_sum]
  ring

theorem binding_corr (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    binding u = 6 * planeC u + (3/2) * g * rungC u := by
  rw [binding_dirs hg hu,Fin.sum_univ_five,planeC,horiz,vert,rungC]
  simp only [show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = 1 from ite_eq_right hn.ne',
    show (box n g).w 2 = 1 from ite_eq_right hn.ne',
    show (box n g).w 3 = 1 from ite_eq_right hn.ne',
    show (box n g).w 4 = 1 from ite_eq_right hn.ne']
  ring

end Bilayer.Order
