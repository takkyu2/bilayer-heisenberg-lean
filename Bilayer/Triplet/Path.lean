module

public import Bilayer.Triplet.Torus

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

def spinMass (u : SpinVec n) := ∑ σ, ‖u σ‖^2

theorem spinMass_eq (g : ℝ) (u : SpinVec n) : spinMass u = mass (P := box n g) u := by
  exact Fintype.sum_equiv (show Bits (Rung n) ≃ Config (box n g) from Equiv.refl _)
    (fun σ => ‖u σ‖^2) (fun σ => ‖u σ‖^2) fun _ => rfl

def score (t : ℝ) (u : SpinVec n) :=
  ∑ σ, (conj (u σ) * path n t u σ).re

theorem score_eq (hg : 0 < g) (u : SpinVec n) :
    score g⁻¹ u = g⁻¹ / 2 * energy (box n g) u + offset n g⁻¹ * spinMass u := by
  have he : energy (box n g) u =
      ∑ σ : Bits (Rung n), (conj (u σ) * swapAction (P := box n g) u σ).re := by
    have h := residue_action (P := box n g) 0 u u
    erw [residue_self (P := box n g), zero_mul, sub_zero] at h
    refine h.trans ?_
    refine Fintype.sum_equiv (show Config (box n g) ≃ Bits (Rung n) from Equiv.refl _)
      (fun σ => (conj (u σ) * (swapAction (P := box n g) u σ - ((0:ℝ):ℂ) * u σ)).re)
      (fun σ => (conj (u σ) * swapAction (P := box n g) u σ).re) (fun σ => ?_)
    rw [Complex.ofReal_zero,zero_mul,sub_zero]
    rfl
  rw [he,score,spinMass,mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [path_apply hg,mul_add,mul_left_comm (conj (u σ)),
      mul_left_comm (conj (u σ)) _ (u σ),Complex.add_re,
      ← Complex.ofReal_ofNat,← Complex.ofReal_div,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,self_dot]

def Lowest (t : ℝ) (u : SpinVec n) : Prop :=
  spinMass u = 1 ∧ ∀ v : SpinVec n, spinMass v = 1 → score t u ≤ score t v

theorem lowest_iff (hg : 0 < g) (u : SpinVec n) :
    Lowest g⁻¹ u ↔ Ground (box n g) u := by
  unfold Lowest Ground
  rw [← spinMass_eq]
  apply and_congr_right
  intro h
  refine forall_congr' fun v => ?_
  rw [← spinMass_eq]
  apply imp_congr_right
  intro hv
  rw [score_eq hg, score_eq hg, hv,h,add_le_add_iff_right,mul_le_mul_iff_right₀ (by positivity)]

theorem vac_dimer (n : ℕ) (g : ℝ) :
    column (0 : Key (Rung n)) = dimer (box n g) := by
  funext σ
  have hf (a b : Bool) : (bell 0 a b : ℂ) = if a ≠ b then (spin a : ℂ) else 0 := by
    cases a <;> cases b <;> norm_num [bell,spin]
  simp only [column,Pi.zero_apply,hf,Fintype.prod_ite_zero,dimer,Opposite,parity,
    Complex.ofReal_prod]
  rfl

theorem encode_zero (g : ℝ) (u : SpinVec n) :
    encode u 0 = pairing (dimer (box n g)) u := by
  rw [encode_apply, ← vac_dimer]
  refine Fintype.sum_equiv (show Bits (Rung n) ≃ Config (box n g) from Equiv.refl _)
    (fun σ => column 0 σ * u σ) (fun σ => conj (column 0 σ) * u σ) (fun σ => ?_)
  rw [column_real]
  rfl

theorem vacuum_nonzero (hg : 0 < g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    encode (R := Rung n) u 0 ≠ 0 := by
  let _ := box_active n hg
  have hd := dimer_overlap (ground_bottom hu) (ground_minimizes hu) (ground_singlet hu).1
    (ground_ne_zero hu)
  have hm : Ground (box n g) (marshall u) :=
    ⟨(marshall_mass _).trans hu.1, fun v hv => (marshall_energy _).trans (hu.2 v hv)⟩
  obtain ⟨c,hc,he⟩ := ground_unique_phase hm hu
  have hc' : c ≠ 0 := fun hz => by simp [hz] at hc
  erw [encode_zero g u,he,pairing_scale]
  exact mul_ne_zero hc' hd

theorem encode_scalar (u v : SpinVec n) :
    ∑ k, conj (encode u k) * encode v k =
      (2:ℂ)^Fintype.card (Rung n) * ∑ σ, conj (u σ) * v σ := by
  simp only [encode_apply u, map_sum,map_mul,column_real,sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h := congrFun (decode_encode v) σ
  rw [decode_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [mul_left_comm, ← h, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem score_zero (u : SpinVec n) :
    (2:ℝ)^Fintype.card (Rung n) * score 0 u =
      ∑ k, (size k : ℝ) * ‖encode u k‖^2 := by
  have h := congrArg Complex.re (encode_scalar u (path n 0 u))
  rw [encode_path,Complex.ofReal_zero,zero_smul,add_zero,
    ← Complex.ofReal_ofNat,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_sum,
    Complex.re_sum] at h
  refine h.symm.trans (sum_congr rfl fun k _ => ?_)
  rw [number_apply,mul_left_comm,← Complex.ofReal_natCast,Complex.re_ofReal_mul,self_dot]

theorem spinMass_pos {u : SpinVec n} (h : u ≠ 0) : 0 < spinMass u := by
  rw [spinMass_eq 0]
  exact (mass_nonneg (P := box n 0) _).lt_of_ne (fun he => h (mass_zero he.symm))

theorem score_zero_min (u : SpinVec n) :
    0 ≤ score 0 u := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ)<2^Fintype.card (Rung n))
  rw [score_zero]
  exact sum_nonneg fun k _ => by positivity

theorem zero_trial (n : ℕ) : ∃ u : SpinVec n, spinMass u = 1 ∧ score 0 u = 0 := by
  let v : SpinVec n := column 0
  have hv : encode v = ((2:ℂ)^Fintype.card (Rung n)) • 1 := by
    rw [show v = decode 1 from decode_one.symm,encode_decode]
  have hp : 0 < spinMass v := spinMass_pos fun he => by
    have h := congrArg (fun z : BellVec n => z 0) hv
    rw [he,map_zero] at h
    simp only [zero_apply,smul_apply,one_apply,↓reduceIte,mul_one] at h
    exact (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) h.symm
  let c : ℂ := ↑(Real.sqrt (spinMass v))⁻¹
  refine ⟨c • v, ?_, ?_⟩
  · have he : spinMass (c • v) = ‖c‖^2 * spinMass v := by
      simp [spinMass, mul_sum,mul_pow]
    rw [he]
    simp [c,sq_abs,Real.sq_sqrt hp.le,inv_pow,hp.ne']
  · apply (mul_eq_zero.mp (show (2:ℝ)^Fintype.card (Rung n) * score 0 (c • v) = 0 from ?_)).resolve_left
      (by positivity)
    rw [score_zero,map_smul,hv]
    exact sum_eq_zero fun k _ => by by_cases hk : k = 0 <;> simp [hk]

theorem Lowest.zero {u : SpinVec n} (h : Lowest 0 u) :
    encode u 0 ≠ 0 ∧ encode u = encode u 0 • (1 : BellVec n) := by
  obtain ⟨v,hv,he⟩ := zero_trial n
  have hu := le_antisymm ((h.2 v hv).trans_eq he) (score_zero_min u)
  have hz := (score_zero u).symm
  rw [hu,mul_zero] at hz
  have heq : encode u = encode u 0 • (1 : BellVec n) := by
    ext k
    by_cases hk : k = 0
    · simp [hk]
    · have hh := (sum_eq_zero_iff_of_nonneg
        (f := fun k => (size k : ℝ) * ‖encode u k‖^2)
        (s := univ) (fun _ _ => by positivity)).mp hz k (mem_univ _)
      have hsize := size_pos hk
      have hq : ‖encode u k‖^2 = 0 := (mul_eq_zero.mp hh).resolve_left (by positivity)
      simpa [hk] using hq
  refine ⟨fun h₀ => ?_,heq⟩
  rw [h₀,zero_smul] at heq
  have hu' : u = 0 := encode_injective (heq.trans (map_zero encode).symm)
  have hm := h.1
  simp [hu',spinMass] at hm

end Bilayer.Triplet
