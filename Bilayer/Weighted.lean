module

public import Bilayer.Model
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Compact.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

theorem exists_ground (P : Period) : ∃ ψ, Ground P ψ := by
  let S := {ψ : Wave P | mass ψ = 1}
  have hc : Continuous (mass (P := P)) := by unfold mass; fun_prop
  have he : Continuous (energy P) := by unfold energy; fun_prop
  have hk : IsCompact S := by
    apply (isCompact_univ_pi (fun _ : Config P => isCompact_closedBall (0 : ℂ) 1)
      ).of_isClosed_subset (isClosed_eq hc continuous_const)
    intro ψ h σ _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb : ‖ψ σ‖ ^ 2 ≤ mass ψ := Finset.single_le_sum
      (f := fun τ => ‖ψ τ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    change mass ψ = 1 at h
    nlinarith
  let σ₀ : Config P := fun _ => false
  have hn : S.Nonempty := by
    refine ⟨fun σ => if σ = σ₀ then 1 else 0, ?_⟩
    simp [S, mass, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  obtain ⟨ψ, hψ, hmin⟩ := hk.exists_isMinOn hn he.continuousOn
  exact ⟨ψ, hψ, fun _ hφ => hmin hφ⟩

theorem flip_twice (P : Period) (l : List (Cell × Bool)) :
    Function.Involutive (flip P l) := by
  intro σ
  funext i
  unfold flip
  simp

def flipPerm (P : Period) (l : List (Cell × Bool)) : Equiv.Perm (Config P) :=
  ⟨flip P l, flip P l, flip_twice P l, flip_twice P l⟩

theorem signs_abs {ι : Type} (f : ι → Bool) (l : List ι) :
    |(l.map (fun x => spin (f x))).prod| = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, ih, mul_one]
    cases h : f i <;> simp [spin]

theorem localState_bound {P : Period} {ψ : Wave P} (h : mass ψ = 1) (w : Word) :
    ‖localState P ψ w‖ ≤ 1 := by
  unfold localState
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ σ, (‖ψ σ‖ ^ 2 + ‖ψ (flip P w.2 σ)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro σ _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        signs_abs (fun i => σ (project P i)) w.1, mul_one]
      nlinarith [sq_nonneg (‖ψ σ‖ - ‖ψ (flip P w.2 σ)‖)]
    _ = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      change (mass ψ + ∑ σ, ‖ψ (flipPerm P w.2 σ)‖ ^ 2) / 2 = 1
      rw [Equiv.sum_comp (flipPerm P w.2) (fun τ => ‖ψ τ‖ ^ 2)]
      change (mass ψ + mass ψ) / 2 = 1
      rw [h]; norm_num

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Translation/Rayleigh.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

/-- Permuting the sites by precomposition is a permutation of configurations. -/
def pre (e : Equiv.Perm (Site P)) : Equiv.Perm (Config P) :=
  Equiv.arrowCongr e.symm (Equiv.refl Bool)

@[simp] theorem pre_apply (e : Equiv.Perm (Site P)) (σ : Config P) :
    pre e σ = σ ∘ e := rfl

theorem exchange_twice (r : Cells P) (d : Fin 5) (σ : Config P) :
    (σ ∘ exchange P r d) ∘ exchange P r d = σ := by
  funext i
  simp [exchange]

/-- The residual quadratic form at a candidate eigenvalue of the swap sum. -/
def residue (L : ℝ) (u v : Wave P) : ℝ :=
  (∑ r : Cells P, ∑ d : Fin 5, P.w d * ∑ σ : Config P, (conj (u σ) * v (σ ∘ exchange P r d)).re) -
  L * ∑ σ : Config P, (conj (u σ) * v σ).re

def Bottom (P : Period) (L : ℝ) : Prop := ∀ u : Wave P, 0 ≤ residue L u u

def Minimizes (L : ℝ) (u : Wave P) : Prop := residue L u u = 0

theorem self_dot (x : ℂ) : (conj x * x).re = ‖x‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem residue_self (L : ℝ) (u : Wave P) :
    residue L u u = energy P u - L * mass u := by simp only [residue, energy, mass, self_dot]

theorem dot_symm (x y : ℂ) : (conj x * y).re = (conj y * x).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem residue_symm (L : ℝ) (u v : Wave P) : residue L u v = residue L v u := by
  unfold residue
  congr 1
  · refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
    apply congrArg (P.w d * ·)
    refine Fintype.sum_equiv (pre (exchange P r d)) _ _ fun σ => ?_
    rw [pre_apply, exchange_twice, dot_symm]
  · congr 1
    exact sum_congr rfl fun σ _ => dot_symm _ _

theorem residue_add (L : ℝ) (u v w : Wave P) :
    residue L (u + v) w = residue L u w + residue L v w := by
  simp only [residue, Pi.add_apply, map_add, add_mul, Complex.add_re, sum_add_distrib, mul_add]
  ring

theorem residue_sub (L : ℝ) (u v w : Wave P) :
    residue L (u - v) w = residue L u w - residue L v w := by
  simp only [residue, Pi.sub_apply, map_sub, sub_mul, Complex.sub_re, sum_sub_distrib, mul_sub]
  ring

theorem residue_real (L t : ℝ) (u v : Wave P) :
    residue L (t • u) v = t * residue L u v := by
  simp only [residue, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.re_ofReal_mul, ← mul_sum]
  simp_rw [mul_left_comm (P.w _) t, ← mul_sum]
  ring

theorem residue_scale (L : ℝ) (c : ℂ) (u : Wave P) :
    residue L (c • u) (c • u) = ‖c‖ ^ 2 * residue L u u := by
  have hd (x y : ℂ) : (conj (c * x) * (c * y)).re = ‖c‖ ^ 2 * (conj x * y).re := by
    rw [map_mul, show conj c * conj x * (c * y) = c * conj c * (conj x * y) by ring,
      Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  simp only [residue, Pi.smul_apply, smul_eq_mul, hd, ← mul_sum]
  simp_rw [mul_left_comm (P.w _) (‖c‖ ^ 2), ← mul_sum]
  ring

theorem mass_scale (c : ℂ) (u : Wave P) : mass (c • u) = ‖c‖ ^ 2 * mass u := by
  simp [mass, mul_pow, mul_sum]

theorem mass_nonneg (u : Wave P) : 0 ≤ mass u := by unfold mass; positivity

theorem mass_zero (hu : mass u = 0) : u = 0 := by
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun σ => ‖u σ‖ ^ 2) (fun _ _ => by positivity)).mp hu
  funext σ
  simpa using hh σ (mem_univ _)

theorem ground_bottom (h : Ground P u) : Bottom P (energy P u) := by
  intro v
  rcases (mass_nonneg v).eq_or_lt with hm | hm
  · have hz := mass_zero hm.symm
    simp [hz, residue]
  let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
  have hc : ‖c‖ ^ 2 = (mass v)⁻¹ := by
    simp [c, sq_abs, Real.sq_sqrt hm.le, inv_pow]
  have hm' : mass (c • v) = 1 := by
    rw [mass_scale, hc, inv_mul_cancel₀ hm.ne']
  have h' : 0 ≤ residue (energy P u) (c • v) (c • v) := by
    rw [residue_self, hm', mul_one]
    exact sub_nonneg.mpr (h.2 _ hm')
  rw [residue_scale, hc] at h'
  exact nonneg_of_mul_nonneg_right h' (by positivity)

theorem ground_minimizes (h : Ground P u) : Minimizes (energy P u) u := by
  rw [Minimizes, residue_self, h.1, mul_one, sub_self]

theorem orthogonal (hl : Bottom P L) (hu : Minimizes L u) (v : Wave P) :
    residue L u v = 0 := by
  have hn (t : ℝ) :
      0 ≤ residue L v v * (t * t) + (2 * residue L u v) * t + 0 := by
    have hm := hl (u + t • v)
    rw [residue_add, residue_real, residue_symm L u, residue_add, residue_real,
      residue_symm L v (u + t • v), residue_add, residue_real,
      residue_symm L v u, show residue L u u = 0 from hu] at hm
    linarith
  have hd := discrim_le_zero hn
  unfold discrim at hd
  nlinarith [sq_nonneg (residue L u v)]

theorem Minimizes.scale (hu : Minimizes L u) (c : ℂ) : Minimizes L (c • u) := by
  rw [Minimizes, residue_scale, show residue L u u = 0 from hu, mul_zero]

theorem Minimizes.sub (hu : Minimizes L u) (hl : Bottom P L) (hv : Minimizes L v) :
    Minimizes L (u - v) := by
  rw [Minimizes, residue_sub, orthogonal hl hu, orthogonal hl hv, sub_zero]

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation/Marshall.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

/-- Product of all x-basis signs on A. -/
def parity (σ : Config P) : ℝ := ∏ r : Cells P, spin (σ (r, false))

theorem parity_sq (σ : Config P) : parity σ ^ 2 = 1 := by
  rw [parity, ← prod_pow]
  refine prod_eq_one fun r _ => ?_
  cases σ (r, false) <;> norm_num [spin]

theorem parity_ne_zero (σ : Config P) : parity σ ≠ 0 := by
  intro h
  have := parity_sq σ
  simp [h] at this

theorem parity_exchange (σ : Config P) (r : Cells P) (d : Fin 5)
    (h : σ ∘ exchange P r d ≠ σ) : parity (σ ∘ exchange P r d) = -parity σ := by
  have hd : σ (r, false) ≠ σ (r - q P (step P d), true) := by
    intro he
    exact h (funext (Equiv.apply_swap_eq_self he))
  have hs : spin (σ (r - q P (step P d), true)) = -spin (σ (r, false)) := by
    cases ha : σ (r, false) <;> cases hb : σ (r - q P (step P d), true) <;>
      simp [ha, hb, spin] at hd ⊢
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ r), ← mul_prod_erase _ (fun i => spin (σ (i, false)))
    (mem_univ r)]
  have aux (s : Cells P) (hn : s ≠ r) : exchange P r d (s, false) = (s, false) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> simp [hn]
  simp only [Function.comp_apply]
  rw [show exchange P r d (r, false) = (r - q P (step P d), true) from
    Equiv.swap_apply_left _ _, hs, neg_mul]
  congr 2
  exact prod_congr rfl fun s hs' => by rw [aux s (mem_erase.mp hs').1]

/-- A real wave with the same pointwise modulus as the original wave. -/
def marshall (u : Wave P) : Wave P := fun σ => ↑(parity σ * ‖u σ‖)

theorem marshall_sq (u : Wave P) (σ : Config P) : ‖marshall u σ‖ ^ 2 = ‖u σ‖ ^ 2 := by
  rw [marshall, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, parity_sq, one_mul]

theorem marshall_mass (u : Wave P) : mass (marshall u) = mass u :=
  sum_congr rfl fun σ _ => marshall_sq u σ

theorem marshall_bond (u : Wave P) (r : Cells P) (d : Fin 5) (σ : Config P) :
    (conj (marshall u σ) * marshall u (σ ∘ exchange P r d)).re ≤
      (conj (u σ) * u (σ ∘ exchange P r d)).re := by
  by_cases h : σ ∘ exchange P r d = σ
  · rw [h, self_dot, self_dot, marshall_sq]
  have hn := neg_le_abs (conj (u σ) * u (σ ∘ exchange P r d)).re
  have hn' := hn.trans (Complex.abs_re_le_norm _)
  rw [norm_mul, Complex.norm_conj] at hn'
  simp only [marshall, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    parity_exchange σ r d h]
  rw [show parity σ * ‖u σ‖ * (-parity σ * ‖u (σ ∘ exchange P r d)‖) =
    -(parity σ ^ 2 * (‖u σ‖ * ‖u (σ ∘ exchange P r d)‖)) by ring, parity_sq, one_mul]
  linarith

theorem marshall_energy (u : Wave P) : energy P (marshall u) ≤ energy P u :=
  sum_le_sum fun r _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun σ _ => marshall_bond u r d σ) (P.nn d)

theorem Minimizes.marshall (hu : Minimizes L u) (hl : Bottom P L) :
    Minimizes L (Translation.marshall u) := by
  apply le_antisymm _ (hl _)
  rw [residue_self, marshall_mass]
  rw [Minimizes, residue_self] at hu
  linarith [marshall_energy u]

theorem coordinate_re (hl : Bottom P L) (hu : Minimizes L u) (σ : Config P) (c : ℂ) :
    (∑ r : Cells P, ∑ d : Fin 5, P.w d * (conj c * u (σ ∘ exchange P r d)).re) =
      L * (conj c * u σ).re := by
  have hz := orthogonal hl hu (fun τ => if τ = σ then c else 0)
  rw [residue_symm, residue, sub_eq_zero] at hz
  simpa only [apply_ite (conj : ℂ →+* ℂ), map_zero, ite_mul, zero_mul,
    apply_ite Complex.re, Complex.zero_re, sum_ite_eq', mem_univ, ite_true] using hz

theorem zero_exchange (hl : Bottom P L) (hu : Minimizes L u) {σ : Config P}
    (hσ : u σ = 0) (r : Cells P) (d : Fin 5) (hd : 0 < P.w d) : u (σ ∘ exchange P r d) = 0 := by
  have hz := coordinate_re hl (hu.marshall hl) σ (parity σ)
  have he (s : Cells P) (e : Fin 5) :
      (conj (↑(parity σ) : ℂ) * marshall u (σ ∘ exchange P s e)).re =
        -‖u (σ ∘ exchange P s e)‖ := by
    by_cases h : σ ∘ exchange P s e = σ
    · simp [h, hσ, marshall]
    simp only [marshall, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      parity_exchange σ s e h]
    rw [← mul_assoc, mul_neg, ← pow_two, parity_sq]
    ring
  simp only [he, show marshall u σ = 0 by simp [marshall, hσ], mul_zero,
    Complex.zero_re, mul_neg, sum_neg_distrib, neg_eq_zero] at hz
  have hr := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg
    (fun d _ => mul_nonneg (P.nn d) (norm_nonneg _)))).mp hz r (mem_univ _)
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (P.nn d) (norm_nonneg _))).mp hr d (mem_univ _)
  exact norm_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd.ne')

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation/Geometry.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

/-- Configuration predicates stable under all the bond swaps. -/
def Stable (Z : Config P → Prop) : Prop :=
  ∀ σ : Config P, Z σ → ∀ (r : Cells P) (d : Fin 5), 0 < P.w d → Z (σ ∘ exchange P r d)

def Join (Z : Config P → Prop) (x y : Site P) : Prop :=
  ∀ σ : Config P, Z σ → Z (σ ∘ Equiv.swap x y)

variable {Z : Config P → Prop} {x y z : Site P}

theorem Join.refl (Z : Config P → Prop) (x : Site P) : Join Z x x := by
  intro σ h
  rw [Equiv.swap_self]
  exact h

theorem Join.symm (h : Join Z x y) : Join Z y x := by
  unfold Join
  rw [Equiv.swap_comm]
  exact h

theorem Join.trans (h : Join Z x y) (g : Join Z y z) : Join Z x z := by
  by_cases hxy : x = y
  · exact hxy.symm ▸ g
  by_cases hxz : x = z
  · rw [hxz]
    exact Join.refl _ _
  intro σ hσ
  rw [Equiv.swap_comm x z, ← Equiv.swap_mul_swap_mul_swap hxy hxz]
  exact g _ (h _ (g _ hσ))

variable [Active P]

theorem Stable.edge (h : Stable Z) (r : Cells P) (d : Fin 5) (hd : d.val < 3) :
    Join Z (r, false) (r - q P (step P d), true) :=
  fun σ hσ => h σ hσ r d (Active.first d hd)

theorem Stable.cell (h : Stable Z) (r : Cells P) : Join Z (r, false) (r, true) := by
  have he := h.edge r 0 (by decide)
  rw [show step P 0 = (0 : Cell) by rfl, map_zero, sub_zero] at he
  exact he

theorem Stable.minus (h : Stable Z) (r : Cells P) (d : Fin 5) (hd : d.val < 3) :
    Join Z (r, false) (r - q P (step P d), false) :=
  (h.edge r d hd).trans (h.cell _).symm

theorem Stable.plus (h : Stable Z) (r : Cells P) (d : Fin 5) (hd : d.val < 3) :
    Join Z (r, false) (r + q P (step P d), false) := by
  have he := (h.minus (r + q P (step P d)) d hd).symm
  rw [add_sub_cancel_right] at he
  exact he

theorem Stable.step_plus (h : Stable Z) (r : Cell) (d : Fin 5) (hd : d.val < 3) :
    Join Z (q P r, false) (q P (r + step P d), false) := by
  rw [map_add]
  exact h.plus _ _ hd

theorem Stable.step_minus (h : Stable Z) (r : Cell) (d : Fin 5) (hd : d.val < 3) :
    Join Z (q P r, false) (q P (r - step P d), false) := by
  rw [map_sub]
  exact h.minus _ _ hd

theorem Stable.hub_aux (h : Stable Z) (i j : ℤ) :
    Join Z (0, false) (q P (i, j), false) := by
  induction j using Int.induction_on with
  | zero =>
    induction i using Int.induction_on with
    | zero =>
      rw [show ((0, 0) : Cell) = 0 by rfl, map_zero]
      exact Join.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      simpa only [show step P 1 = ((1, 0) : Cell) by rfl, Prod.mk_add_mk, add_zero] using
        h.step_plus (n, 0) 1 (by decide)
    | pred n ih =>
      refine ih.trans ?_
      simpa only [show step P 1 = ((1, 0) : Cell) by rfl, Prod.mk_sub_mk, sub_zero] using
        h.step_minus (-(n : ℤ), 0) 1 (by decide)
  | succ n ih =>
    refine ih.trans ?_
    simpa only [show step P 2 = ((0, 1) : Cell) by rfl, Prod.mk_add_mk, add_zero] using
      h.step_plus (i, n) 2 (by decide)
  | pred n ih =>
    refine ih.trans ?_
    simpa only [show step P 2 = ((0, 1) : Cell) by rfl, Prod.mk_sub_mk, sub_zero] using
      h.step_minus (i, -(n : ℤ)) 2 (by decide)

theorem Stable.hub (h : Stable Z) (i : Site P) : Join Z (0, false) i := by
  obtain ⟨r, b⟩ := i
  have hq : Function.Surjective (q P) := P.onto
  obtain ⟨⟨a, k⟩, rfl⟩ := hq r
  cases b
  · exact h.hub_aux a k
  · exact (h.hub_aux a k).trans (h.cell _)

theorem Stable.perm (h : Stable Z) {σ : Config P} (hσ : Z σ) (e : Equiv.Perm (Site P)) :
    Z (σ ∘ e) := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => exact hσ
  | mul_swap f a b _ ih =>
    exact ((h.hub a).symm.trans (h.hub b)) _ ih

theorem zero_perm (hl : Bottom P L) (hu : Minimizes L u) {σ : Config P}
    (hσ : u σ = 0) (e : Equiv.Perm (Site P)) : u (σ ∘ e) = 0 := by
  have hz : Stable (P := P) (fun τ => u τ = 0) := fun _ h => zero_exchange hl hu h
  exact hz.perm hσ e

/-- The ground space has dimension at most one on each orbit of site permutations. -/
theorem proportional (hl : Bottom P L) (hu : Minimizes L u) (hv : Minimizes L v)
    (σ : Config P) (e : Equiv.Perm (Site P)) :
    v σ * u (σ ∘ e) = u σ * v (σ ∘ e) := by
  have hx := (hu.scale (v σ)).sub hl (hv.scale (u σ))
  have hz : (v σ • u - u σ • v) σ = 0 := by
    simp [mul_comm]
  exact sub_eq_zero.mp (zero_perm hl hx hz e)

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

def shift (a : Cells P) : Equiv.Perm (Site P) :=
  Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl Bool)

@[simp] theorem shift_apply (a : Cells P) (i : Site P) :
    shift a i = (a + i.1, i.2) := rfl

def translate (a : Cells P) (u : Wave P) : Wave P := fun σ => u (σ ∘ shift a)

theorem exchange_shift (a r : Cells P) (d : Fin 5) (i : Site P) :
    exchange P (a + r) d (shift a i) = shift a (exchange P r d i) := by
  have hs (x y : Site P) : Equiv.swap (shift a x) (shift a y) (shift a i) =
      shift a (Equiv.swap x y i) := by
    rw [← Equiv.symm_trans_swap_trans x y (shift a)]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  unfold exchange
  rw [add_sub_assoc]
  exact hs (r, false) (r - q P (step P d), true)

theorem translate_mass (a : Cells P) (u : Wave P) : mass (translate a u) = mass u :=
  Fintype.sum_equiv (pre (shift a)) _ _ fun _ => rfl

theorem translate_energy (a : Cells P) (u : Wave P) : energy P (translate a u) = energy P u := by
  refine Fintype.sum_equiv (Equiv.addLeft a).symm _ _ fun r => ?_
  refine sum_congr rfl fun d _ => ?_
  apply congrArg (P.w d * ·)
  refine Fintype.sum_equiv (pre (shift a)) _ _ fun σ => ?_
  have he : (σ ∘ exchange P r d) ∘ shift a =
      (σ ∘ shift a) ∘ exchange P ((Equiv.addLeft a).symm r) d := by
    funext i
    simp only [Function.comp_apply, ← exchange_shift]
    rw [show a + (Equiv.addLeft a).symm r = r from (Equiv.addLeft a).apply_symm_apply r]
  simp only [translate, pre_apply, he]

theorem Minimizes.translate (hu : Minimizes L u) (a : Cells P) :
    Minimizes L (Translation.translate a u) := by
  rw [Minimizes, residue_self, translate_mass, translate_energy, ← residue_self]
  exact hu

theorem Minimizes.add (hu : Minimizes L u) (hl : Bottom P L) (hv : Minimizes L v) :
    Minimizes L (u + v) := by
  rw [Minimizes, residue_add, orthogonal hl hu, orthogonal hl hv, add_zero]

theorem minimizes_sum {α : Type*} (hl : Bottom P L) (s : Finset α) (f : α → Wave P)
    (h : ∀ i, Minimizes L (f i)) : Minimizes L (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Minimizes, residue]
  | @insert i t hit ih =>
    rw [sum_insert hit]
    exact (h i).add hl ih

def symmetrize (u : Wave P) : Wave P := ∑ a : Cells P, translate a (marshall u)

theorem symmetrize_apply (u : Wave P) (σ : Config P) :
    symmetrize u σ = ∑ a : Cells P, marshall u (σ ∘ shift a) :=
  Finset.sum_apply (M := fun _ : Config P => ℂ) σ univ (fun a : Cells P => translate a (marshall u))

theorem Minimizes.symmetrize (hu : Minimizes L u) (hl : Bottom P L) :
    Minimizes L (Translation.symmetrize u) :=
  minimizes_sum hl _ _ (fun a => (hu.marshall hl).translate a)

theorem symmetrize_invariant (u : Wave P) (σ : Config P) (a : Cells P) :
    symmetrize u (σ ∘ shift a) = symmetrize u σ := by
  simp only [symmetrize_apply]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  have he : (σ ∘ shift a) ∘ shift b = σ ∘ shift (a + b) := by
    funext i
    simp [add_assoc]
  exact congrArg (marshall u) he

theorem parity_shift (a : Cells P) (σ : Config P) : parity (σ ∘ shift a) = parity σ :=
  Fintype.prod_equiv (Equiv.addLeft a) _ _ fun _ => rfl

theorem symmetrize_nonzero {σ : Config P} (hσ : u σ ≠ 0) : symmetrize u σ ≠ 0 := by
  have hs : 0 < ∑ a : Cells P, ‖u (σ ∘ shift a)‖ := by
    refine sum_pos' (fun _ _ => norm_nonneg _) ⟨0, mem_univ _, ?_⟩
    have he : σ ∘ shift (0 : Cells P) = σ := by
      funext i
      simp
    rw [he]
    exact norm_pos_iff.mpr hσ
  simp only [symmetrize_apply, marshall, parity_shift, ← Complex.ofReal_sum,
    ← mul_sum, ne_eq, Complex.ofReal_eq_zero]
  exact mul_ne_zero (parity_ne_zero σ) hs.ne'

theorem invariant [Active P] (hl : Bottom P L) (hu : Minimizes L u) (a : Cells P) (σ : Config P) :
    u (σ ∘ shift a) = u σ := by
  by_cases hσ : u σ = 0
  · exact (zero_perm hl hu hσ (shift a)).trans hσ.symm
  have hp := proportional hl hu (hu.symmetrize hl) σ (shift a)
  rw [symmetrize_invariant, mul_comm (u σ)] at hp
  exact mul_left_cancel₀ (symmetrize_nonzero hσ) hp

end Bilayer.Translation

namespace Bilayer

open Translation

/-- Every normalized isotropic ground vector is invariant under cell translations. -/
theorem ground_translate {P : Period} [Active P] {ψ : Wave P} (h : Ground P ψ) (a : Cells P) (σ : Config P) :
    ψ (fun i => σ (a + i.1, i.2)) = ψ σ :=
  invariant (ground_bottom h) (ground_minimizes h) a σ

/-- Translation invariance of the probability distribution in the x basis. -/
theorem ground_translate_mass {P : Period} [Active P] {ψ : Wave P} (h : Ground P ψ)
    (a : Cells P) (σ : Config P) :
    ‖ψ (fun i => σ (a + i.1, i.2))‖ ^ 2 = ‖ψ σ‖ ^ 2 := by
  rw [ground_translate h a σ]

end Bilayer
