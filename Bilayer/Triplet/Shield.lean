module

public import Bilayer.Triplet.Reframe

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # Confinement of the exact vacuum and estimates on the full quotient -/

def admissible (z U r V C : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ b ∈ Set.Icc (0:ℝ) r,
  let s := 3*stake z u + (r-b)
  let p := stake z u + b
  vacuumBill z u s p b ≤ V ∧ vacantBill z s p b ≤ C/4 + credit u ∧
  doubleCost z s p + fall z s b + credit u ≤ 2*(C/4 + credit u)

variable {U r V C : ℝ}

set_option maxHeartbeats 900000 in
theorem deviation_test (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (ha : admissible z U r V C)
    (hd : deviationSize z u n (ratio u) ≤ r) :
    deviationSize z u n (ratio u) ≤ u * (2 * V) := by
  have ht := ratio_pos hu.1 (hu.2.trans hU)
  let x := scaled z n (ratio u)
  have h (i : Rung n) (a : Bool) :
      total (stripVac (remainder z u i (i+lattice n a) x)) ≤ V := by
    obtain ⟨b,hb,hi,hj,hp,he⟩ := corrected_pieces hz hu.1.le hn ht.le hd i a
    exact (vacuum_bill hz hu.1.le (site_ne i a) (scaled_vac z n ht.le) hi hj hp he
      (paint_single _ _ z ht.le)).trans (ha u ⟨hu.1.le,hu.2⟩ b hb).1
  have hc : 0 < (Fintype.card (Rung n) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← deviation_total hz u n ht.le,equilibrium hn hz ⟨hu.1,hu.2.trans hU⟩,total_neg,
    total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1,
    mul_left_comm (Fintype.card (Rung n) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hu.1.le
  rw [map_sum,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (total_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_sum]
  refine (total_sum _ _).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h i true) (h i false)

theorem confined (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (ha : admissible z U r V C)
    (hr : 0 < r) (hV : 0 ≤ V) (hv : U * (2*V) < r) :
    deviationSize z u n (ratio u) < r := by
  by_contra! hR
  have h₀ : deviationSize z 0 n (ratio 0) ≤ r := by rw [dev_zero]; exact hr.le
  obtain ⟨s,⟨hs,hsu⟩,he⟩ := intermediate_value_Icc hu.1.le
    (dev_continuous z n (hu.2.trans hU)) (show r ∈ Set.Icc _ _ from ⟨h₀,hR⟩)
  change deviationSize z s n (ratio s) = r at he
  have hp : 0 < s := hs.lt_of_ne fun h => hr.ne (by rw [← he,← h,dev_zero])
  have hm := deviation_test hn hz hU ⟨hp,hsu.trans hu.2⟩ ha he.le
  exact hv.not_ge (he.ge.trans (hm.trans
    (mul_le_mul_of_nonneg_right (hsu.trans hu.2) (by positivity))))

theorem reduced_bound (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (ha : admissible z U r V C)
    (hd : deviationSize z u n (ratio u) ≤ r) (y : BellVec n) :
    total (fluct (reduced z u n) (scaled z n (ratio u)) y) ≤
      (C + 4*credit u) * total (number y) := by
  have ht := ratio_pos hu.1 (hu.2.trans hU)
  rw [sum_bill hn _ _ (scaled_vac z n ht.le)]
  refine (total_sum _ _).trans ?_
  rw [show C + 4*credit u = (C/4 + credit u)*4 by ring,mul_assoc,← edge_count,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun a _ => ?_)
  obtain ⟨b,hb,hi,hj,hp,he⟩ := corrected_pieces hz hu.1.le hn ht.le hd i a
  obtain ⟨_,h₁,h₂⟩ := ha u ⟨hu.1.le,hu.2⟩ b hb
  exact bill_le hz hu.1.le (site_ne i a) (scaled_vac z n ht.le) hi hj hp he
    (paint_single _ _ z ht.le) (paint_single _ _ z ht.le) h₁ h₂ y

theorem improved_gap (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/2) (hU' : 0 ≤ U)
    (hg : 0 < g) (h : 1 ≤ g*U + U*(4*credit U)) (ha : admissible z U r V C)
    (hr : 0 < r) (hV : 0 ≤ V) (hv : U * (2*V) < r)
    {x : Wave (box n g)} (hx : Ground (box n g) x) :
    RayleighGap (box n g) x (g-C) := by
  obtain ⟨u,hu,he,hu'⟩ := effective hg hU' h
  have hd := confined hn hz hU hu ha hr hV hv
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
