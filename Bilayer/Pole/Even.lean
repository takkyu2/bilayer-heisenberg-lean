module

public import Bilayer.Pole.Reach

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP XY.Square.Dots
open XY (Op adOp ev ev_smul ev_adjoint iter_action iter_adjoint)

variable {n : ℕ} {g : ℝ} {M : Wall n} {a : Vertex n → ℝ}
variable {A B : Op (Vertex n)} {S : Vertex n → Prop} {u : Wave (box n g)}
set_option maxHeartbeats 550000

theorem bond_twins {e : Bond n} (hi : bank M (firstSite e) = true)
    (hj : bank M (lastSite e) = true) :
    Twins (divide M) (term e) (term (flipLink M e)) := by
  have hn : firstSite e ≠ lastSite e := by simp [firstSite,lastSite]
  rw [term_flip]
  exact XY.Square.Poles.inside (divide M) (i:=⟨_,hi⟩) (j:=⟨_,hj⟩)
    (fun q => hn (congrArg Subtype.val q)) (1/2) 1

theorem step_twins (u : Wave (box n g)) (hi : Inside M (grow S))
    (ha : localized S A) (hb : localized (opposite M S) B) (ht : Twins (divide M) A B) :
    Twins (divide M) (adOp (shifted u) A) (adOp (shifted u) B) := by
  rw [step_eq,step_eq,← Equiv.sum_comp (swapLinks M)
    (fun e => (amount g e : ℂ) • adOp (term e) B)]
  apply twins_sum
  intro e
  change Twins _ _ ((amount g (flipLink M e) : ℂ) • adOp (term (flipLink M e)) B)
  rw [amount_flip]
  by_cases h : touches S e
  · have hj := bond_twins (e:=e) (hi _ (.inr ⟨e,h,.inl rfl⟩)) (hi _ (.inr ⟨e,h,.inr rfl⟩))
    have hm := ((hj.mul ht).sub (ht.mul hj)).smul (amount g e : ℂ)
    rw [Complex.conj_ofReal] at hm
    exact hm
  rw [remote ha h,remote hb (mt (touch_opposite M S e).mp h),smul_zero]
  exact Twins.zero _

def nested (u : Wave (box n g)) (a : Vertex n → ℝ) (k : ℕ) : Op (Vertex n) :=
  (adOp (shifted u))^[k] (field a)

theorem nested_support (u : Wave (box n g)) (a : Vertex n → ℝ) (M : Wall n) (k : ℕ) :
    localized (reach a k) (nested u a k) ∧
      localized (opposite M (reach a k)) (nested u (shadow M a) k) := by
  induction k with
  | zero =>
    refine ⟨field_support (a:=a) (fun _ h => h),field_support (a:=shadow M a) ?_⟩
    intro i h
    simpa only [shadow,neg_ne_zero,opposite,reach] using h
  | succ k ih =>
    simp only [nested,Function.iterate_succ_apply',reach]
    exact ⟨spread u ih.1,spread_opposite u ih.2⟩

theorem nested_twins (u : Wave (box n g)) {k : ℕ} (h : Inside M (reach a k)) :
    Twins (divide M) (nested u a k) (nested u (shadow M a) k) := by
  induction k with
  | zero => exact paired (a:=a) (M:=M) h
  | succ k ih =>
    obtain ⟨ha,hb⟩ := nested_support u a M k
    simp only [nested,Function.iterate_succ_apply']
    exact step_twins u h ha hb (ih fun i hi => h i (.inl hi))

section
variable {X : Type} [Fintype X] {v : XY.Wave X} {F G H : Op X}

theorem apply_both (v : XY.Wave X) (F G : Op X) :
    ev v (Fᴴ * G) = star (F *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
  change star v ⬝ᵥ ((Fᴴ * G) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec,Matrix.star_mulVec,Matrix.dotProduct_mulVec]

theorem even_cross (hh : H.IsHermitian) (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hv : H *ᵥ v = 0) (k : ℕ) :
    (ev v (G * (H^(k+k) * F))).re =
      (-1:ℝ)^k * (ev v ((adOp H)^[k] F * (adOp H)^[k] G)).re := by
  have he : ev v (((adOp H)^[k] F)ᴴ * (adOp H)^[k] G) =
      ev v ((H^k * F)ᴴ * (H^k * G)) := by
    rw [apply_both,apply_both,iter_action hv,iter_action hv,Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  have hc := congrArg Complex.re (ev_adjoint v (G * (H^(k+k) * F)))
  rw [Complex.conj_re,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    hg.eq,hf.eq,(hh.pow _).eq,mul_assoc] at hc
  rw [iter_adjoint hh hf,Matrix.smul_mul,ev_smul,Matrix.conjTranspose_mul,
    (hh.pow _).eq,hf.eq,mul_assoc,← mul_assoc (H^k),← pow_add] at he
  rw [← hc,← he,show (-1:ℂ) = ((-1:ℝ):ℂ) by simp,← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end

/-- Static reflection applied to k-fold commutators fixes the alternating
sign of the reflected even energy moments. -/
theorem even_wall (hg : 0 ≤ g) (hu : Ground (box n g) u) {k : ℕ}
    (ha : Inside M (reach a k)) :
    0 ≤ (-1:ℝ)^k * (Dynamic.probe u (a+shadow M a) (k+k) -
      Dynamic.probe u (a-shadow M a) (k+k)) := by
  have h := static hg hu (nested_twins u ha)
  erw [← readout_probe hu.1 (k+k) (a+shadow M a),← readout_probe hu.1 (k+k) (a-shadow M a)]
  rw [polarize _ ((shifted_hermitian u).pow (k+k)),even_cross (shifted_hermitian u)
    (show (field a).IsHermitian from field_adj _)
    (show (field (shadow M a)).IsHermitian from field_adj _) (shifted_kernel hu)]
  have hsq : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
  rw [mul_left_comm _ 4,← mul_assoc ((-1:ℝ)^k),hsq,one_mul]
  exact mul_nonneg (by norm_num) h

theorem two_wall (hg : 0 ≤ g) (hu : Ground (box n g) u) (ha : Inside M (reach a 1)) :
    Dynamic.probe u (a+shadow M a) 2 ≤ Dynamic.probe u (a-shadow M a) 2 := by
  have h := even_wall hg hu ha
  norm_num at h
  linarith only [h]

theorem four_wall (hg : 0 ≤ g) (hu : Ground (box n g) u) (ha : Inside M (reach a 2)) :
    Dynamic.probe u (a-shadow M a) 4 ≤ Dynamic.probe u (a+shadow M a) 4 := by
  have h := even_wall hg hu ha
  norm_num at h
  linarith only [h]

end Bilayer.Pole
