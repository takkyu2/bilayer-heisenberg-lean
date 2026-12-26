module

public import Bilayer.Triplet.Net

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # Summing the certified losses over the whole torus -/

def accounts (z U r V : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ b ∈ Set.Icc (0:ℝ) r, ∃ m : ℕ,
    net z u r b ≤ V + credit u * slope m r b

variable {U r V C W : ℝ}

set_option maxHeartbeats 750000 in
theorem net_total (hn : 0 < n) (hz : 0 < z) (hu : u ∈ Set.Ioc (0:ℝ) U) (ht : 0 ≤ t)
    (ha : accounts z U r V)
    (hr : deviationSize z u n t ≤ r) :
    let x := scaled z n t
    total (stripVac (∑ i : Rung n, ∑ a, remainder z u i (i+lattice n a) x)) ≤
      Fintype.card (Rung n) * (2*V) := by
  let x := scaled z n t
  let b := common z u x
  obtain ⟨m,hm⟩ := ha u ⟨hu.1.le,hu.2⟩ b (common_mem hn hz u ht hr)
  let E (i : Rung n) (a : Bool) := stripVac (remainder z u i (i+lattice n a) x)
  have h₁ (i : Rung n) (a : Bool) := (net_bound hn hz hu.1.le ht hr i a).trans hm
  have h₂ (i : Rung n) :
      (∑ a, total (E i a)) +
        (∑ a, (losses z u t i (i+lattice n a) + losses z u t (i+lattice n a) i)) ≤
      2*V + 2*credit u * slope m r b := by
    rw [← sum_add_distrib]
    refine (sum_le_sum (fun a _ => h₁ i a)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
    norm_num
    ring
  have h₃ := sum_le_sum (s:=univ) (fun i _ => h₂ i)
  rw [sum_add_distrib,roots hn,sum_const,card_univ,nsmul_eq_mul,mul_add] at h₃
  have h₄ := sum_le_sum (s:=univ) (fun i _ => star_loss hn hz hu.1.le ht hr m i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₄
  have h₅ : ∑ i, ∑ a, total (E i a) ≤ (Fintype.card (Rung n) : ℝ)*(2*V) :=
    le_of_add_le_add_right ((add_le_add le_rfl h₄).trans h₃)
  dsimp only
  simp only [map_sum]
  exact (total_sum _ _).trans ((sum_le_sum fun i _ => total_sum _ _).trans h₅)

theorem net_test (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (ha : accounts z U r V)
    (hd : deviationSize z u n (ratio u) ≤ r) :
    deviationSize z u n (ratio u) ≤ u * (2 * V) := by
  have ht := ratio_pos hu.1 (hu.2.trans hU)
  have hc : 0 < (Fintype.card (Rung n) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← deviation_total hz u n ht.le,equilibrium hn hz ⟨hu.1,hu.2.trans hU⟩,total_neg,
    total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1,
    mul_left_comm (Fintype.card (Rung n) : ℝ)]
  exact mul_le_mul_of_nonneg_left (net_total hn hz hu ht.le ha hd) hu.1.le

theorem net_confined (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (ha : accounts z U r V)
    (hr : 0 < r) (hV : 0 ≤ V) (hv : U * (2*V) < r) :
    deviationSize z u n (ratio u) < r := by
  by_contra! hR
  have h₀ : deviationSize z 0 n (ratio 0) ≤ r := by rw [dev_zero]; exact hr.le
  obtain ⟨s,⟨hs,hsu⟩,he⟩ := intermediate_value_Icc hu.1.le
    (dev_continuous z n (hu.2.trans hU)) (show r ∈ Set.Icc _ _ from ⟨h₀,hR⟩)
  change deviationSize z s n (ratio s) = r at he
  have hp : 0 < s := hs.lt_of_ne fun h => hr.ne (by rw [← he,← h,dev_zero])
  have hm := net_test hn hz hU ⟨hp,hsu.trans hu.2⟩ ha he.le
  exact hv.not_ge (he.ge.trans (hm.trans
    (mul_le_mul_of_nonneg_right (hsu.trans hu.2) (by positivity))))

theorem gap_net (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2) (hU' : 0 ≤ U)
    (hg : 0 < g) (h : 1 ≤ g*U + U*(4*credit U)) (ha : admissible z U r W C)
    (ha' : accounts z U r V)
    (hr : 0 < r) (hV : 0 ≤ V) (hv : U * (2*V) < r)
    {x : Wave (box n g)} (hx : Ground (box n g) x) :
    RayleighGap (box n g) x (g-C) := by
  obtain ⟨u,hu,he,hu'⟩ := effective hg hU' h
  have hd := net_confined hn hz hU hu ha' hr hV hv
  have hb := reduced_bound hn hz hU hu ha hd.le
  rw [he] at hb
  have ht := ratio_product (show u ∈ Set.Icc (0:ℝ) (1/2) from ⟨hu.1.le,hu.2.trans hU⟩)
  rw [he] at ht
  apply gap_of_eigen hg.le hx
  intro ε v hp hne hev
  have h₁ := encode_eigen hg (n := n) x v hev
  have hn' : encode (R := Rung n) v ≠ 0 :=
    fun h' => hne (encode_injective (R := Rung n) (h'.trans (map_zero (encode (R := Rung n))).symm))
  have hm : tilt z (encode (R := Rung n) v) ≠ 0 :=
    fun h' => hn' (tilt_injective hz (h'.trans (map_zero _).symm))
  have h₂ := (h₁.tilted hz).corrected ht
  rw [mul_add,← Complex.ofReal_mul,← mul_assoc _ g⁻¹ ε,ht] at h₂
  have h₃ := ((branch_equation hg (n:=n) hx).tilted hz).corrected ht
  have hh := excitation_bound (scaled_vac z n (inv_pos.mpr hg).le) h₃ hu.1.le
    (mul_pos hu.1 hp) hb hm h₂
  exact (mul_le_mul_iff_right₀ hu.1).mp (by linarith)

end Bilayer.Triplet
