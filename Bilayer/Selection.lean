module
public import Bilayer.Decouple

/-!
# Ground states and the zero-rung selection

In the x basis, σᶻ is a toggle, hence twice total z spin is the sum of
the two x-ladder operators. The proof first works in the full complex
space and only then identifies the charge-zero Rayleigh minimizers.
-/
@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate

namespace Bilayer
open Translation

variable {n : ℕ} {g : ℝ} {P : Period}

/-- Twice total physical z spin vanishes. -/
def Neutral (u : Wave P) : Prop := ∀ σ, ∑ i, u (toggle i σ) = 0

def Canonical (P : Period) (u : Wave P) : Prop :=
  mass u = 1 ∧ Neutral u ∧ ∀ v : Wave P, mass v = 1 → Neutral v → energy P u ≤ energy P v

def Singlet (u : Wave P) : Prop := Sector 0 u ∧ ∀ b, jump b u = 0

theorem Singlet.neutral {u : Wave P} (h : Singlet u) : Neutral u := by
  intro σ
  have hm (i : Site P) : u (toggle i σ) = move true i u σ + move false i u σ := by
    cases e : σ i <;> simp [move, e]
  simp_rw [hm,sum_add_distrib]
  change jump true u σ + jump false u σ = 0
  rw [h.2,h.2]; simp

theorem Singlet.scale {u : Wave P} (h : Singlet u) (z : ℂ) : Singlet (z • u) := by
  refine ⟨fun σ hs => ?_, fun b => ?_⟩
  · simp [h.1 σ hs]
  · rw [jump_scalar, h.2 b, smul_zero]

theorem canonical_iff (h : ∀ u, Ground P u → Neutral u) (u : Wave P) :
    Canonical P u ↔ Ground P u := by
  constructor
  · rintro ⟨hu,hn,hm⟩
    obtain ⟨v,hv⟩ := exists_ground P
    exact ⟨hu, fun w hw => (hm v hv.1 (h v hv)).trans (hv.2 w hw)⟩
  · intro hu
    exact ⟨hu.1,h u hu,fun w hw _ => hu.2 w hw⟩

theorem plane_canonical (v : Wave (plane n)) : Canonical (plane n) v ↔ Ground (plane n) v :=
  canonical_iff (fun _ h => Singlet.neutral (ground_singlet h)) _

def tensor (v w : Wave (plane n)) : Wave (box n 0) :=
  fun σ => v (restrictLayer σ false) * w (restrictLayer σ true)

@[simp] theorem tensor_apply (v w : Wave (plane n)) (x y : Config (plane n)) :
    tensor v w (combine x y) = v x * w y := by
  have e : splitConfig n (combine x y) = (x,y) := (splitConfig n).apply_symm_apply _
  exact congrArg (fun a => v a.1 * w a.2) e

theorem tensor_slices (v w : Wave (plane n)) :
    (∀ y, sliceL (tensor v w) y = w y • v) ∧ ∀ x, sliceR (tensor v w) x = v x • w := by
  exact ⟨fun y => funext fun x => by simp [sliceL,mul_comm],
    fun x => funext fun y => by simp [sliceR]⟩

theorem tensor_mass (v w : Wave (plane n)) : mass (tensor v w) = mass v * mass w := by
  rw [(split_mass _).2]
  simp only [(tensor_slices v w).2,mass_scale,← sum_mul]; rfl

theorem tensor_toggle (x y : Config (plane n)) (i : Site (plane n)) (ℓ : Bool) :
    toggle (twoPlanes n (i,ℓ)) (combine x y) =
      if ℓ then combine x (toggle i y) else combine (toggle i x) y := by
  funext k
  obtain ⟨⟨j,b⟩,rfl⟩ := (twoPlanes n).surjective k
  cases ℓ <;> cases b <;> simp [toggle,combine_apply]

theorem tensor_jump (v w : Wave (plane n)) (b : Bool) :
    jump b (tensor v w) = tensor (jump b v) w + tensor v (jump b w) := by
  funext σ
  obtain ⟨⟨x,y⟩,rfl⟩ := (splitConfig n).symm.surjective σ
  change (∑ k, move b k (tensor v w) (combine x y)) = (_ + _ : Wave (box n 0)) (combine x y)
  rw [← Equiv.sum_comp (twoPlanes n) (fun k => move b k (tensor v w) (combine x y)),
    Fintype.sum_prod_type,Pi.add_apply,tensor_apply,tensor_apply]
  simp only [Fintype.sum_bool, jump, sum_mul, mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [move,combine_apply,tensor_toggle,ite_true,Bool.false_eq_true,ite_false,tensor_apply]
  split_ifs <;> ring

theorem tensor_singlet {v w : Wave (plane n)} (hv : Singlet v) (hw : Singlet w) :
    Singlet (tensor v w) := by
  have hj (b : Bool) : jump b (tensor v w) = 0 := by
    rw [tensor_jump,hv.2,hw.2]
    ext; simp [tensor]
  refine ⟨?_,hj⟩
  intro σ hσ
  have h := jump_commutator (tensor v w) σ
  rw [hj,hj,jump_zero,jump_zero] at h
  have hh : (charge σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  simpa [hh] using h.symm

def splitLoss (v : Wave (plane n)) (u : Wave (box n 0)) : ℝ :=
  (∑ y, residue (energy (plane n) v) (sliceL u y) (sliceL u y)) +
    ∑ x, residue (energy (plane n) v) (sliceR u x) (sliceR u x)

theorem splitLoss_eq (v : Wave (plane n)) (u : Wave (box n 0)) :
    splitLoss v u = energy (box n 0) u - 2 * energy (plane n) v * mass u := by
  simp only [splitLoss, residue_self,sum_sub_distrib,← mul_sum,
    ← (split_mass u).1,← (split_mass u).2,decouple_energy]
  ring

theorem splitLoss_nonneg {v : Wave (plane n)} (h : Ground (plane n) v)
    (u : Wave (box n 0)) : 0 ≤ splitLoss v u :=
  add_nonneg (sum_nonneg fun _ _ => ground_bottom h _) (sum_nonneg fun _ _ => ground_bottom h _)

theorem tensor_loss {v : Wave (plane n)} (hv : Ground (plane n) v) :
    splitLoss v (tensor v v) = 0 := by
  have hs := tensor_slices v v
  have ht (x) : residue (energy (plane n) v) (v x • v) (v x • v) = 0 :=
    (ground_minimizes hv).scale _
  simp [splitLoss,hs.1,hs.2,ht]

theorem tensor_ground {v : Wave (plane n)} (hv : Ground (plane n) v) :
    Ground (box n 0) (tensor v v) := by
  have hm : mass (tensor v v) = 1 := by rw [tensor_mass, hv.1, one_mul]
  have he := tensor_loss hv
  rw [splitLoss_eq,hm] at he
  refine ⟨hm, fun u hu => ?_⟩
  have h := splitLoss_nonneg hv u
  rw [splitLoss_eq,hu] at h
  linarith

theorem plane_line {v w : Wave (plane n)} (hv : Ground (plane n) v)
    (hw : Minimizes (energy (plane n) v) w) : ∃ z : ℂ, w = z • v :=
  sector_proportional (ground_bottom hv) hw (ground_minimizes hv)
    (hw.neutral (ground_bottom hv)) (ground_singlet hv).1 (ground_ne_zero hv)

theorem zero_product {v : Wave (plane n)} {u : Wave (box n 0)}
    (hv : Ground (plane n) v) (hu : Ground (box n 0) u) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ u = z • tensor v v := by
  have ht := tensor_ground hv
  have hb := ground_bottom hv
  have hz : splitLoss v u = 0 := by
    have he := tensor_loss hv
    rw [splitLoss_eq,ht.1] at he
    rw [splitLoss_eq,hu.1,ground_energy_eq hu ht]
    exact he
  have hL : ∀ y, Minimizes (energy (plane n) v) (sliceL u y) :=
    fun y => (sum_eq_zero_iff_of_nonneg (fun t _ => hb (sliceL u t))).mp
      ((add_eq_zero_iff_of_nonneg (sum_nonneg fun t _ => hb (sliceL u t))
        (sum_nonneg fun t _ => hb (sliceR u t))).mp hz).1 y (mem_univ _)
  have hR : ∀ x, Minimizes (energy (plane n) v) (sliceR u x) :=
    fun x => (sum_eq_zero_iff_of_nonneg (fun t _ => hb (sliceR u t))).mp
      ((add_eq_zero_iff_of_nonneg (sum_nonneg fun t _ => hb (sliceL u t))
        (sum_nonneg fun t _ => hb (sliceR u t))).mp hz).2 x (mem_univ _)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (ground_ne_zero hv)
  change v a ≠ 0 at ha
  obtain ⟨c,hc⟩ := plane_line hv (hR a)
  have eq : u = (c / v a) • tensor v v := by
    funext σ
    obtain ⟨⟨x,y⟩,rfl⟩ := (splitConfig n).symm.surjective σ
    obtain ⟨d,hd⟩ := plane_line hv (hL y)
    have e : d * v a = c * v y := (congrFun hd a).symm.trans (congrFun hc y)
    change sliceL u y x = c / v a * tensor v v (combine x y)
    rw [hd, Pi.smul_apply,smul_eq_mul,tensor_apply]
    field_simp
    linear_combination v x * e
  exact ⟨_,phase_of_normalized ht.1 hu.1 eq,eq⟩

theorem box_singlet (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    Singlet u := by
  rcases hg.eq_or_lt with rfl|hp
  · obtain ⟨v,hv⟩ := exists_ground (plane n)
    obtain ⟨z,_,rfl⟩ := zero_product hv hu
    exact (tensor_singlet (ground_singlet hv) (ground_singlet hv)).scale z
  · let _ := box_active n hp
    exact ground_singlet hu

theorem box_unique (hg : 0 ≤ g) {u v : Wave (box n g)}
    (hu : Ground (box n g) u) (hv : Ground (box n g) v) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • u := by
  rcases hg.eq_or_lt with rfl|hp
  · obtain ⟨w,hw⟩ := exists_ground (plane n)
    obtain ⟨z,hz,rfl⟩ := zero_product hw hu
    obtain ⟨t,ht,rfl⟩ := zero_product hw hv
    exact ⟨t/z, by simp [hz,ht], by rw [smul_smul,div_mul_cancel₀ _
      (norm_pos_iff.mp (hz.symm ▸ zero_lt_one : (0:ℝ) < ‖z‖))]⟩
  · let _ := box_active n hp
    exact ground_unique_phase hu hv

theorem box_canonical (hg : 0 ≤ g) (u : Wave (box n g)) :
    Canonical (box n g) u ↔ Ground (box n g) u :=
  canonical_iff (fun _ h => (box_singlet hg h).neutral) _

theorem box_line (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    ∀ v : Wave (box n g), Minimizes (energy (box n g) u) v → ∃ z : ℂ, v = z • u := by
  intro v hv
  rcases (mass_nonneg v).eq_or_lt with h|h
  · exact ⟨0,by rw [zero_smul]; exact mass_zero h.symm⟩
  let c := ((Real.sqrt (mass v))⁻¹ : ℝ)
  have hc : c ≠ 0 := by unfold c; positivity
  have hmv : mass ((c : ℂ) • v) = 1 := by
    rw [mass_scale,Complex.norm_real, Real.norm_eq_abs,sq_abs]
    simp [c,inv_pow,Real.sq_sqrt h.le, h.ne']
  have he := hv.scale (c : ℂ)
  rw [Minimizes,residue_self,hmv,mul_one,sub_eq_zero] at he
  obtain ⟨z,_,hz⟩ := box_unique hg hu ⟨hmv,fun w hw => he.trans_le (hu.2 w hw)⟩
  exact ⟨(c:ℂ)⁻¹*z, by rw [mul_smul,← hz,inv_smul_smul₀ (by exact_mod_cast hc : (c:ℂ) ≠ 0)]⟩

theorem box_translate (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (a : Cells (box n g)) (σ : Config (box n g)) :
    u (σ ∘ shift a) = u σ := by
  obtain ⟨z,hz⟩ := box_line hg hu (symmetrize u)
    ((ground_minimizes hu).symmetrize (ground_bottom hu))
  have hn : z ≠ 0 := by
    obtain ⟨s,hs⟩ := Function.ne_iff.mp (ground_ne_zero hu)
    intro e
    exact symmetrize_nonzero hs (by rw [hz,e,zero_smul]; rfl)
  have h := symmetrize_invariant u σ a
  rw [hz] at h
  exact mul_left_cancel₀ hn h

end Bilayer
