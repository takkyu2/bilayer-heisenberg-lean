module

public import Bilayer.Weighted

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Translation/Sectors.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

/-- Action of the sum of swaps on an amplitude. -/
def swapAction (u : Wave P) (σ : Config P) : ℂ :=
  ∑ r : Cells P, ∑ d : Fin 5, (P.w d : ℂ) * u (σ ∘ exchange P r d)

theorem Minimizes.eigen (hu : Minimizes L u) (hl : Bottom P L) (σ : Config P) :
    swapAction u σ = (L : ℂ) * u σ := by
  apply Complex.ext
  · simp only [swapAction, Complex.re_sum, Complex.re_ofReal_mul]
    simpa only [map_one, one_mul] using coordinate_re hl hu σ 1
  · simp only [swapAction, Complex.im_sum, Complex.im_ofReal_mul]
    simpa only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
      using coordinate_re hl hu σ Complex.I

theorem residue_action (L : ℝ) (u v : Wave P) :
    residue L u v = ∑ σ : Config P, (conj (u σ) * (swapAction v σ - (L : ℂ) * v σ)).re := by
  have hm (σ : Config P) : (conj (u σ) * ((L : ℂ) * v σ)).re =
      L * (conj (u σ) * v σ).re := by
    rw [← mul_assoc, mul_comm _ (L : ℂ), mul_assoc, Complex.re_ofReal_mul]
  have hw (c : ℝ) (x y : ℂ) : (conj x * (↑c * y)).re = c * (conj x * y).re := by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  simp only [residue, swapAction, mul_sub, Complex.sub_re, hm, mul_sum, Complex.re_sum,
    sum_sub_distrib, hw]
  congr 1
  rw [sum_comm (f := fun (σ : Config P) (r : Cells P) =>
        ∑ d : Fin 5, P.w d * (conj (u σ) * v (σ ∘ exchange P r d)).re)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem minimizes_of_eigen (h : ∀ σ, swapAction u σ = (L : ℂ) * u σ) : Minimizes L u := by
  rw [Minimizes, residue_action]
  simp [h]

/-- Total x spin, in units with ℏ equal to one. -/
def charge (σ : Config P) : ℤ :=
  (∑ i, if σ i then (1 : ℤ) else 0) - (Fintype.card (Cells P) : ℤ)

def Sector (m : ℤ) (u : Wave P) : Prop := ∀ σ, charge σ ≠ m → u σ = 0

def component (m : ℤ) (u : Wave P) : Wave P := fun σ => if charge σ = m then u σ else 0

theorem charge_perm (σ : Config P) (e : Equiv.Perm (Site P)) :
    charge (σ ∘ e) = charge σ := by
  unfold charge
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem charge_card (σ : Config P) :
    charge σ = (Fintype.card {i // σ i = true} : ℤ) - (Fintype.card (Cells P) : ℤ) := by
  rw [charge, sum_boole, Fintype.card_subtype]

theorem perm_of_charge_eq {σ τ : Config P} (h : charge σ = charge τ) :
    ∃ e : Equiv.Perm (Site P), τ = σ ∘ e := by
  rw [charge_card, charge_card, sub_left_inj, Nat.cast_inj] at h
  let e : {i // τ i = true} ≃ {i // σ i = true} := Fintype.equivOfCardEq h.symm
  refine ⟨e.extendSubtype, ?_⟩
  funext i
  rw [Function.comp_apply]
  by_cases hi : τ i = true
  · rw [e.extendSubtype_apply_of_mem i hi]
    exact hi.trans (e ⟨i, hi⟩).property.symm
  · rw [e.extendSubtype_apply_of_not_mem i hi]
    exact (Bool.not_eq_true _ ▸ hi : τ i = false).trans
      (show σ (e.toCompl ⟨i, hi⟩) = false by
        rw [← Bool.not_eq_true]
        exact (e.toCompl ⟨i, hi⟩).property).symm

variable {m : ℤ}

theorem component_sector (m : ℤ) (u : Wave P) : Sector m (component m u) := by
  intro σ h
  simp [component, h]

theorem Minimizes.component (hu : Minimizes L u) (hl : Bottom P L) (m : ℤ) :
    Minimizes L (Translation.component m u) := by
  apply minimizes_of_eigen
  intro σ
  simp only [swapAction, Translation.component, charge_perm]
  by_cases hm : charge σ = m
  · simp only [hm, ite_true]
    exact hu.eigen hl _
  · simp [hm]

theorem Sector.marshall (hs : Sector m u) : Sector m (Translation.marshall u) := by
  intro σ h
  simp [Translation.marshall, hs σ h]

variable [Active P]

theorem Sector.at_nonzero (hs : Sector m u) (hu : Minimizes L u) (hl : Bottom P L)
    (hn : u ≠ 0) {σ : Config P} (hσ : charge σ = m) : u σ ≠ 0 := by
  intro hz
  apply hn
  funext τ
  by_cases ht : charge τ = m
  · obtain ⟨e, rfl⟩ := perm_of_charge_eq (hσ.trans ht.symm)
    exact zero_perm hl hu hz e
  · exact hs τ ht

theorem sector_proportional (hl : Bottom P L) (hu : Minimizes L u) (hv : Minimizes L v)
    (hs : Sector m u) (ht : Sector m v) (hn : v ≠ 0) : ∃ c : ℂ, u = c • v := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hn
  have hp : charge σ = m := by
    by_contra h
    exact hσ (ht σ h)
  refine ⟨u σ / v σ, ?_⟩
  funext τ
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  by_cases hτ : charge τ = m
  · obtain ⟨e, rfl⟩ := perm_of_charge_eq (hp.trans hτ.symm)
    rw [eq_div_iff hσ, mul_comm _ (v σ)]
    exact proportional hl hu hv σ e
  · simp [hs τ hτ, ht τ hτ]

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation/Ladder.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

/-- Flip exactly one spin of a configuration. -/
def toggle (i : Site P) (σ : Config P) : Config P :=
  fun j => if j = i then !σ i else σ j

@[simp] theorem toggle_at (i : Site P) (σ : Config P) : toggle i σ i = !σ i := by
  simp [toggle]

theorem toggle_other (σ : Config P) {i j : Site P} (h : j ≠ i) :
    toggle i σ j = σ j := by simp [toggle, h]

@[simp] theorem toggle_twice (i : Site P) (σ : Config P) : toggle i (toggle i σ) = σ := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def toggleEquiv (i : Site P) : Equiv.Perm (Config P) :=
  ⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩

theorem toggle_commute (i j : Site P) (σ : Config P) :
    toggle i (toggle j σ) = toggle j (toggle i σ) := by
  by_cases h : i = j
  · rw [h]
  funext k
  by_cases hi : k = i
  · simp [toggle, hi, h]
  · by_cases hj : k = j <;> simp [toggle, hi, hj, Ne.symm h]

theorem toggle_perm (σ : Config P) (e : Equiv.Perm (Site P)) (i : Site P) :
    toggle i (σ ∘ e) = toggle (e i) σ ∘ e := by
  funext j
  simp [toggle]

def delta (b : Bool) : ℤ := if b then 1 else -1

theorem charge_toggle (i : Site P) (σ : Config P) :
    charge (toggle i σ) = charge σ - delta (σ i) := by
  unfold charge
  rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => if σ j then (1 : ℤ) else 0) (mem_univ i)]
  have hs : (∑ j ∈ univ.erase i, if toggle i σ j then (1 : ℤ) else 0) =
      ∑ j ∈ univ.erase i, if σ j then (1 : ℤ) else 0 :=
    sum_congr rfl fun _ h => by rw [toggle_other σ (mem_erase.mp h).1]
  rw [hs, toggle_at]
  cases σ i <;> simp [delta] <;> ring

/-- The local ladder operator that produces the indicated output spin. -/
def move (b : Bool) (i : Site P) (u : Wave P) : Wave P :=
  fun σ => if σ i = b then u (toggle i σ) else 0

/-- Raising for true, lowering for false. -/
def jump (b : Bool) (u : Wave P) : Wave P := fun σ => ∑ i, move b i u σ

@[simp] theorem jump_zero (b : Bool) : jump b (0 : Wave P) = 0 := by
  funext σ
  simp [jump, move]

theorem jump_covariant (b : Bool) (u : Wave P) (σ : Config P) (e : Equiv.Perm (Site P)) :
    jump b u (σ ∘ e) = jump b (u ∘ pre e) σ := by
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [move, toggle_perm, Function.comp_apply, pre_apply]

theorem jump_swapAction (b : Bool) (u : Wave P) (σ : Config P) :
    swapAction (jump b u) σ = jump b (swapAction u) σ := by
  unfold swapAction
  simp only [jump_covariant]
  unfold jump
  simp only [mul_sum]
  have ht (r : Cells P) : (∑ d : Fin 5, ∑ i, (P.w d : ℂ) * move b i (u ∘ pre (exchange P r d)) σ) =
      ∑ i, ∑ d : Fin 5, (P.w d : ℂ) * move b i (u ∘ pre (exchange P r d)) σ := sum_comm
  simp only [ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : σ i = b <;> simp [move, h]

theorem jump_scalar (b : Bool) (c : ℂ) (u : Wave P) :
    jump b (c • u) = c • jump b u := by
  funext σ
  simp only [jump, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : σ i = b <;> simp [move, h]

theorem Minimizes.jump (hu : Minimizes L u) (hl : Bottom P L) (b : Bool) :
    Minimizes L (Translation.jump b u) := by
  apply minimizes_of_eigen
  have he : swapAction u = (L : ℂ) • u := funext (hu.eigen hl)
  intro σ
  rw [jump_swapAction, he, jump_scalar]
  rfl

theorem Sector.jump {m : ℤ} (hs : Sector m u) (b : Bool) :
    Sector (m + delta b) (Translation.jump b u) := by
  intro σ h
  apply sum_eq_zero
  intro i _
  by_cases hi : σ i = b
  · have hq : charge (toggle i σ) ≠ m := by
      rw [charge_toggle, hi]
      omega
    simp [move, hi, hs _ hq]
  · simp [move, hi]

/-- Unnormalized complex inner product on amplitudes. -/
def pairing (u v : Wave P) : ℂ := ∑ σ, conj (u σ) * v σ

theorem pairing_self (u : Wave P) : pairing u u = (mass u : ℂ) := by
  rw [pairing, mass, Complex.ofReal_sum]
  exact sum_congr rfl fun σ _ => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp] theorem pairing_zero_left (u : Wave P) : pairing (0 : Wave P) u = 0 := by simp [pairing]

@[simp] theorem pairing_zero_right (u : Wave P) : pairing u 0 = 0 := by simp [pairing]

theorem pairing_sub (u v w : Wave P) : pairing u (v - w) = pairing u v - pairing u w := by
  simp [pairing, mul_sub, sum_sub_distrib]

theorem pairing_scale (u v : Wave P) (c : ℂ) : pairing u (c • v) = c * pairing u v := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pairing_jump (b : Bool) (u v : Wave P) :
    pairing u (jump b v) = pairing (jump (!b) u) v := by
  simp only [pairing, jump, mul_sum, map_sum, sum_mul]
  rw [sum_comm, sum_comm (f := fun (σ : Config P) (i : Site P) => conj (move (!b) i u σ) * v σ)]
  refine sum_congr rfl fun i _ => Fintype.sum_equiv (toggleEquiv i) _ _ fun σ => ?_
  by_cases h : σ i = b <;> simp [move, toggleEquiv, h]

theorem jump_zero_of_reverse {b : Bool} (h : jump (!b) (jump b u) = 0) : jump b u = 0 := by
  have hz := pairing_jump (!b) u (jump b u)
  rw [h, Bool.not_not, pairing_zero_right, pairing_self] at hz
  exact mass_zero (Complex.ofReal_eq_zero.mp hz.symm)

theorem move_commute {i j : Site P} (h : i ≠ j) (a b : Bool) (u : Wave P) (σ : Config P) :
    move a i (move b j u) σ = move b j (move a i u) σ := by
  by_cases hi : σ i = a <;> by_cases hj : σ j = b <;>
    simp [move, hi, hj, toggle_other σ h, toggle_other σ h.symm, toggle_commute j i σ]

theorem move_jump (a b : Bool) (u : Wave P) (σ : Config P) (i : Site P) :
    move a i (jump b u) σ = ∑ j, move a i (move b j u) σ := by
  by_cases h : σ i = a <;> simp [move, jump, h]

theorem move_commutator (i : Site P) (u : Wave P) (σ : Config P) :
    move true i (move false i u) σ - move false i (move true i u) σ =
      (delta (σ i) : ℂ) * u σ := by
  cases h : σ i <;> simp [move, h, delta]

theorem delta_sum (σ : Config P) : ∑ i, delta (σ i) = 2 * charge σ := by
  have he (i : Site P) : delta (σ i) = 2 * (if σ i then 1 else 0) - 1 := by
    cases σ i <;> norm_num [delta]
  simp only [he, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Site, Fintype.card_prod, Fintype.card_bool, charge]
  push_cast
  ring

theorem jump_commutator (u : Wave P) (σ : Config P) :
    jump true (jump false u) σ - jump false (jump true u) σ =
      2 * (charge σ : ℂ) * u σ := by
  change (∑ i, move true i (jump false u) σ) - (∑ j, move false j (jump true u) σ) = _
  simp only [move_jump]
  rw [sum_comm (f := fun (j i : Site P) => move false j (move true i u) σ),
    ← sum_sub_distrib]
  calc
    _ = ∑ i, (delta (σ i) : ℂ) * u σ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, sum_eq_single i]
      · exact move_commutator _ _ _
      · intro j _ hj
        exact sub_eq_zero.mpr (move_commute hj.symm _ _ _ _)
      · simp
    _ = _ := by
      rw [← sum_mul, ← Int.cast_sum, delta_sum]
      push_cast
      rfl

theorem Sector.mass_difference {m : ℤ} (hs : Sector m u) :
    mass (Translation.jump false u) - mass (Translation.jump true u) =
      2 * (m : ℝ) * mass u := by
  have hc : Translation.jump true (Translation.jump false u) -
      Translation.jump false (Translation.jump true u) = (2 * (m : ℂ)) • u := by
    funext σ
    rw [Pi.sub_apply, jump_commutator, Pi.smul_apply, smul_eq_mul]
    by_cases hm : charge σ = m
    · rw [hm]
    · rw [hs σ hm, mul_zero, mul_zero]
  have hp := congrArg (pairing u) hc
  rw [pairing_sub, pairing_jump true u, pairing_jump false u, Bool.not_true, Bool.not_false,
    pairing_self, pairing_self, pairing_scale, pairing_self] at hp
  apply Complex.ofReal_injective
  push_cast
  exact hp

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation/Dimer.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

def Opposite (σ : Config P) : Prop :=
  ∀ r, σ (r, false) ≠ σ (r, true)

/-- Tensor product of A–B singlets, omitting the overall normalization. -/
def dimer (P : Period) : Wave P := fun σ => if Opposite σ then (parity σ : ℂ) else 0

def classicalNeel (P : Period) : Config P := fun i => !i.2

theorem neel_opposite (P : Period) : Opposite (classicalNeel P) := by
  intro r
  simp [classicalNeel]

theorem neel_charge (P : Period) : charge (classicalNeel P) = 0 := by
  rw [charge, Fintype.sum_prod_type]
  simp [classicalNeel]

theorem parity_toggle_A (σ : Config P) (r : Cells P) :
    parity (toggle (r, false) σ) = -parity σ := by
  have hn (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ r), ← mul_prod_erase _ (fun i => spin (σ (i, false)))
    (mem_univ r), toggle_at, hn, neg_mul]
  congr 2
  refine prod_congr rfl fun s hs => ?_
  rw [toggle_other σ (by simp [(mem_erase.mp hs).1])]

theorem parity_toggle_B (σ : Config P) (r : Cells P) :
    parity (toggle (r, true) σ) = parity σ := by
  exact prod_congr rfl fun s _ => by rw [toggle_other σ (by simp)]

theorem opposite_toggle (σ : Config P) (r : Cells P) :
    Opposite (toggle (r, false) σ) ↔ Opposite (toggle (r, true) σ) := by
  unfold Opposite
  refine forall_congr' fun s => ?_
  by_cases hs : s = r
  · subst s
    cases ha : σ (r, false) <;> cases hb : σ (r, true) <;> simp [toggle, ha, hb]
  · simp [toggle, hs]

theorem dimer_cancel (b : Bool) (σ : Config P) (r : Cells P) :
    move b (r, true) (dimer P) σ + move b (r, false) (dimer P) σ = 0 := by
  by_cases ho : Opposite (toggle (r, true) σ)
  · have he : σ (r, true) = σ (r, false) := by
      have ht := ho r
      cases ha : σ (r, false) <;> cases hb : σ (r, true) <;> simp [toggle, ha, hb] at ht ⊢
    by_cases hb : σ (r, false) = b <;>
      simp [move, dimer, opposite_toggle σ r, ho, parity_toggle_A, parity_toggle_B, he, hb]
  · simp [move, dimer, opposite_toggle σ r, ho]

theorem dimer_singlet (P : Period) (b : Bool) : jump b (dimer P) = 0 := by
  funext σ
  rw [jump, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dimer_cancel, sum_const_zero, Pi.zero_apply]

theorem dimer_term (u : Wave P) (σ : Config P) :
    conj (dimer P σ) * marshall u σ = ↑(if Opposite σ then ‖u σ‖ else (0 : ℝ)) := by
  by_cases h : Opposite σ
  · simp only [dimer, marshall, h, ite_true, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_assoc, ← pow_two, parity_sq, one_mul]
  · simp [dimer, h]

variable [Active P]

theorem dimer_overlap (hl : Bottom P L) (hu : Minimizes L u) (hs : Sector 0 u) (hn : u ≠ 0) :
    pairing (dimer P) (marshall u) ≠ 0 := by
  have hp : 0 < ∑ σ : Config P, if Opposite σ then ‖u σ‖ else (0 : ℝ) := by
    refine sum_pos' (fun σ _ => by split <;> positivity)
      ⟨classicalNeel P, mem_univ _, ?_⟩
    simp only [neel_opposite, ite_true]
    exact norm_pos_iff.mpr (hs.at_nonzero hu hl hn (neel_charge P))
  simp only [pairing, dimer_term, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  exact hp.ne'

theorem balanced_singlet (hl : Bottom P L) (hu : Minimizes L u) (hs : Sector 0 u)
    (b : Bool) : jump b u = 0 := by
  by_cases hn : u = 0
  · simp [hn]
  have hm := dimer_overlap hl hu hs hn
  have hv : marshall u ≠ 0 := fun h => hm (by rw [h, pairing_zero_right])
  have hw := (hu.jump hl b).jump hl (!b)
  have hq : Sector 0 (jump (!b) (jump b u)) := by
    have ha := (hs.jump b).jump (!b)
    rw [show 0 + delta b + delta (!b) = 0 by cases b <;> norm_num [delta]] at ha
    exact ha
  obtain ⟨c, he⟩ := sector_proportional hl hw (hu.marshall hl) hq hs.marshall hv
  have hc := congrArg (pairing (dimer P)) he
  rw [pairing_jump (!b), dimer_singlet, pairing_zero_left, pairing_scale] at hc
  have hc' := (mul_eq_zero.mp hc.symm).resolve_right hm
  apply jump_zero_of_reverse
  rw [he, hc', zero_smul]

end Bilayer.Translation

/- Adapted for weighted bilayers from HoneycombLean/Translation/Singlet.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation

variable {P : Period} {L : ℝ} {u v : Wave P}

theorem Sector.zero_of_lower {m : ℤ} (hs : Sector m u) (hm : 0 < m)
    (hz : Translation.jump false u = 0) : u = 0 := by
  by_contra hn
  have hu : 0 < mass u := (mass_nonneg u).lt_of_ne (fun h => hn (mass_zero h.symm))
  have hp : 0 < 2 * (m : ℝ) * mass u := by positivity
  have hd := hs.mass_difference
  rw [hz, show mass (0 : Wave P) = 0 by simp [mass]] at hd
  linarith [mass_nonneg (Translation.jump true u)]

theorem Sector.zero_of_raise {m : ℤ} (hs : Sector m u) (hm : m < 0)
    (hz : Translation.jump true u = 0) : u = 0 := by
  by_contra hn
  have hu : 0 < mass u := (mass_nonneg u).lt_of_ne (fun h => hn (mass_zero h.symm))
  have hp : 2 * (m : ℝ) * mass u < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by exact_mod_cast hm)) hu
  have hd := hs.mass_difference
  rw [hz, show mass (0 : Wave P) = 0 by simp [mass]] at hd
  linarith [mass_nonneg (Translation.jump false u)]

variable [Active P]

theorem all_sectors (hl : Bottom P L) {m : ℤ} (hu : Minimizes L u) (hs : Sector m u) :
    Sector 0 u ∧ ∀ b, jump b u = 0 := by
  induction m using Int.induction_on generalizing u with
  | zero => exact ⟨hs, balanced_singlet hl hu hs⟩
  | succ n ih =>
    have ht : Sector (n : ℤ) (jump false u) := by
      have h := hs.jump false
      rw [show (n : ℤ) + 1 + delta false = n by simp [delta]] at h
      exact h
    have hz := jump_zero_of_reverse ((ih (hu.jump hl false) ht).2 (!false))
    have hu' := hs.zero_of_lower (by omega) hz
    simp [hu', Sector]
  | pred n ih =>
    have ht : Sector (-(n : ℤ)) (jump true u) := by
      have h := hs.jump true
      rw [show -(n : ℤ) - 1 + delta true = -(n : ℤ) by simp [delta]] at h
      exact h
    have hz := jump_zero_of_reverse ((ih (hu.jump hl true) ht).2 (!true))
    have hu' := hs.zero_of_raise (by omega) hz
    simp [hu', Sector]

theorem Minimizes.neutral (hu : Minimizes L u) (hl : Bottom P L) : Sector 0 u := by
  intro σ hσ
  have hs := (all_sectors hl (hu.component hl (charge σ)) (component_sector _ _)).1 σ hσ
  simpa [Translation.component] using hs

omit [Active P] in
theorem ground_ne_zero (h : Ground P u) : u ≠ 0 := by
  intro hz
  have hm := h.1
  simp [hz, mass] at hm

omit [Active P] in
theorem ground_energy_eq (h : Ground P u) (g : Ground P v) : energy P u = energy P v :=
  le_antisymm (h.2 v g.1) (g.2 u h.1)

omit [Active P] in
theorem phase_of_normalized (hu : mass u = 1) (hv : mass v = 1)
    {c : ℂ} (h : v = c • u) : ‖c‖ = 1 := by
  rw [h, mass_scale, hu, mul_one] at hv
  nlinarith [norm_nonneg c]

end Bilayer.Translation

namespace Bilayer

open Translation

/-- Every finite-volume ground vector has total x spin zero, and both
total ladder operators annihilate it. This is the spin-zero condition. -/
theorem ground_singlet {P : Period} [Active P] {ψ : Wave P} (h : Ground P ψ) :
    Sector 0 ψ ∧ ∀ b, jump b ψ = 0 := by
  have hl := ground_bottom h
  have hu := ground_minimizes h
  have hs := hu.neutral hl
  exact ⟨hs, balanced_singlet hl hu hs⟩

/-- The ground vector is unique up to a phase on every finite quotient. -/
theorem ground_unique_phase {P : Period} [Active P] {ψ φ : Wave P} (h : Ground P ψ) (g : Ground P φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  have hv := ground_minimizes g
  rw [ground_energy_eq g h] at hv
  obtain ⟨c, hc⟩ := sector_proportional (ground_bottom h) hv (ground_minimizes h)
    (ground_singlet g).1 (ground_singlet h).1 (ground_ne_zero h)
  exact ⟨c, phase_of_normalized h.1 g.1 hc, hc⟩

/-- The support in the x basis is exactly the neutral sector. -/
theorem ground_support {P : Period} [Active P] {ψ : Wave P} (h : Ground P ψ) (σ : Config P) :
    ψ σ ≠ 0 ↔ charge σ = 0 := by
  have hs := (ground_singlet h).1
  exact ⟨fun hn => byContradiction fun hσ => hn (hs σ hσ),
    hs.at_nonzero (ground_minimizes h) (ground_bottom h) (ground_ne_zero h)⟩

/-- The bipartite sign rule, with a single global phase. -/
theorem ground_marshall {P : Period} [Active P] {ψ : Wave P} (h : Ground P ψ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ σ, ψ σ = c * ↑(parity σ * ‖ψ σ‖) := by
  have hm : Ground P (marshall ψ) := by
    refine ⟨(marshall_mass _).trans h.1, fun φ hφ => ?_⟩
    exact (marshall_energy _).trans (h.2 φ hφ)
  obtain ⟨c, hc, he⟩ := ground_unique_phase hm h
  exact ⟨c, hc, fun σ => congrFun he σ⟩

end Bilayer
