module

public import Bilayer.OpticalGap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer
open Translation Ward

/-!
# The transverse mode sum rule

The diagonal spin is twice physical Sˣ. Summing with opposite sublattice
signs therefore gives 4|F| times the staggered physical average. The ground
state equation removes the extensive ground energy from its first moment.
-/

variable {P : Period} {g δ : ℝ} {n : ℕ} {ω : State}

def diagonalSpin (f : Config P → ℝ) (u : Wave P) : Wave P :=
  fun σ => (f σ : ℂ) * u σ

def mode (a : Site P → ℝ) (σ : Config P) : ℝ :=
  ∑ i, a i * spin (σ i)

theorem diagonal_mass (f : Config P → ℝ) (u : Wave P) :
    mass (diagonalSpin f u) = ∑ σ, ‖u σ‖^2 * (f σ)^2 := by
  simp only [mass, diagonalSpin, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def invert (P : Period) : Equiv.Perm (Config P) where
  toFun σ i := !σ i
  invFun σ i := !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem ground_invert {u : Wave P} (hu : Ground P u) : Ground P (u ∘ invert P) := by
  have he : energy P (u ∘ invert P) = energy P u := by
    refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
    exact congrArg (P.w d * ·) (Fintype.sum_equiv (invert P) _ _ fun σ => rfl)
  exact ⟨(Fintype.sum_equiv (invert P) _ (fun σ => ‖u σ‖^2) (fun _ => rfl)).trans hu.1,
    fun v hv => he.trans_le (hu.2 v hv)⟩

theorem mode_perp (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (a : Site (box n g) → ℝ) : pairing u (diagonalSpin (mode a) u) = 0 := by
  let P := box n g
  obtain ⟨z,hz,he⟩ := box_unique hg hu (ground_invert hu)
  have zin (σ : Config P) : u (invert P σ) = z * u σ := congrFun he σ
  have neg (σ : Config P) : mode a (invert P σ) = - mode a σ := by
    rw [mode, mode, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    change a i * spin (!σ i) = _
    cases σ i <;> simp [spin]
  have eq : pairing u (diagonalSpin (mode a) u) = -pairing u (diagonalSpin (mode a) u) := by
    rw [pairing, ← sum_neg_distrib]
    refine Fintype.sum_equiv (invert P) _ _ fun σ => ?_
    simp only [diagonalSpin, neg, zin, map_mul, Complex.ofReal_neg]
    have h : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      norm_num
    linear_combination -(conj (u σ) * (mode a σ : ℂ) * u σ) * h
  exact neg_eq_self.mp eq.symm

def dotRe (x y : ℂ) : ℝ := (conj x * y).re

theorem dot_diagonal (x y : ℂ) (s t : ℝ) :
    (conj ((s:ℂ) * x) * ((t:ℂ) * y)).re = s * t * dotRe x y := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rfl

theorem dot_abs (x y : ℂ) : |dotRe x y| ≤ (‖x‖^2 + ‖y‖^2)/2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem diagonal_pair (u : Wave P) (f h : Config P → ℝ) (L : ℝ) :
    residue L (diagonalSpin f u) (diagonalSpin h u) =
      (∑ r : Cells P, ∑ d : Fin 5, P.w d * ∑ σ : Config P,
        f σ * h (σ ∘ exchange P r d) * dotRe (u σ) (u (σ ∘ exchange P r d))) -
      L * ∑ σ, f σ * h σ * dotRe (u σ) (u σ) := by
  simp only [residue, diagonalSpin, dot_diagonal]

theorem diagonal_sum_rule {u : Wave P} (hu : Ground P u) (f : Config P → ℝ) :
    (pairing (diagonalSpin f u) (excitation P u *ᵥ diagonalSpin f u)).re =
      ∑ r : Cells P, ∑ d : Fin 5, P.w d * ∑ σ : Config P,
        -(f σ - f (σ ∘ exchange P r d))^2 / 4 * dotRe (u σ) (u (σ ∘ exchange P r d)) := by
  let w := diagonalSpin (fun σ => (f σ)^2) u
  let L := energy P u
  have h₁ : residue L u w = 0 := orthogonal (ground_bottom hu) (ground_minimizes hu) w
  have h₂ : residue L w u = 0 := (residue_symm L w u).trans h₁
  have h₃ : residue L (diagonalSpin f u) (diagonalSpin f u) / 2 =
      (2 * residue L (diagonalSpin f u) (diagonalSpin f u) - residue L u w - residue L w u) / 4 :=
    by rw [h₁,h₂]; ring
  have h₄ : u = diagonalSpin (fun _ => 1) u := by funext σ; simp [diagonalSpin]
  rw [excitation_residue, h₃]
  conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [h₄]
  conv_lhs => arg 1; arg 2; arg 3; rw [h₄]
  simp only [w, diagonal_pair, one_mul, mul_one, sq]
  rw [show ∀ a b c d : ℝ, 2 * (a - b) - (c - b) - (d - b) = 2 * a - c - d from
    fun a b c d => by ring, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_left_comm, ← mul_sub, ← mul_sub, mul_div_assoc]
  congr 1
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  ring

theorem mode_swap (a : Site P → ℝ) (σ : Config P) {i j : Site P} (hij : i ≠ j) :
    mode a σ - mode a (σ ∘ Equiv.swap i j) =
      (a i - a j) * (spin (σ i) - spin (σ j)) := by
  rw [mode, mode, ← sum_sub_distrib, ← sum_subset (subset_univ {i,j}) ?_, sum_pair hij]
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]

theorem mode_bond (a : Site P → ℝ) {u : Wave P} (hu : mass u = 1)
    {i j : Site P} (hij : i ≠ j) :
    (∑ σ : Config P, -(mode a σ - mode a (σ ∘ Equiv.swap i j))^2 / 4 *
        dotRe (u σ) (u (σ ∘ Equiv.swap i j))) ≤ (a i - a j)^2 := by
  have hnorm : (∑ σ, ‖u (σ ∘ Equiv.swap i j)‖^2) = 1 :=
    (Fintype.sum_equiv (pre (Equiv.swap i j)) _ (fun σ => ‖u σ‖^2) (fun _ => rfl)).trans hu
  calc
    _ ≤ ∑ σ, (a i - a j)^2 * ((‖u σ‖^2 + ‖u (σ ∘ Equiv.swap i j)‖^2)/2) := by
      refine sum_le_sum fun σ _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0:ℝ)<4),
        mode_swap a σ hij, mul_pow]
      refine mul_le_mul ?_ (dot_abs _ _) (abs_nonneg _) (sq_nonneg _)
      cases σ i <;> cases σ j <;> norm_num [spin] <;> nlinarith [sq_nonneg (a i - a j)]
    _ = _ := by rw [← mul_sum, ← sum_div, sum_add_distrib, hnorm, ← mass, hu]; ring

def degree (P : Period) : ℝ := ∑ d, P.w d

theorem degree_box (n : ℕ) (hg : 0 ≤ g) : degree (box n g) = g + 4 * cost n := by
  unfold degree
  rw [Fin.sum_univ_five]
  change max g 0 + cost n + cost n + cost n + cost n = _
  rw [max_eq_left hg]
  ring

theorem degree_bound (n : ℕ) (hg : 0 ≤ g) : degree (box n g) ≤ g+4 := by
  rw [degree_box n hg, cost]
  split <;> linarith

theorem dirichlet_le (a : Site P → ℝ) :
    bonds P (fun i j => (a i - a j)^2) ≤
      2 * degree P * ∑ i, (a i)^2 := by
  unfold bonds degree
  rw [sum_comm, show 2 * ∑ d, P.w d = ∑ d, 2 * P.w d from mul_sum _ _ _, sum_mul]
  refine sum_le_sum fun d _ => ?_
  let t := q P (step P d)
  have hs : (∑ r : Cells P, a (r-t,true)^2) = ∑ r : Cells P, a (r,true)^2 :=
    Fintype.sum_equiv (Equiv.subRight t) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ r : Cells P, P.w d * (2 * (a (r,false)^2 + a (r-t,true)^2)) := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (P.nn d)
      change (a (r,false) - a (r-t,true))^2 ≤ _
      nlinarith [sq_nonneg (a (r,false) + a (r-t,true))]
    _ = _ := by
      rw [← mul_sum, ← mul_sum, sum_add_distrib, hs, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, sum_add_distrib]
      ring

theorem mode_energy {u : Wave P} (hu : Ground P u) (a : Site P → ℝ) :
    (pairing (diagonalSpin (mode a) u)
      (excitation P u *ᵥ diagonalSpin (mode a) u)).re ≤
      bonds P (fun i j => (a i - a j)^2) := by
  rw [diagonal_sum_rule hu]
  refine sum_le_sum fun r _ => sum_le_sum fun d _ =>
    mul_le_mul_of_nonneg_left (mode_bond a hu.1 ?_) (P.nn d)
  simp

theorem RayleighGap.mode_bound (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (h : RayleighGap (box n g) u δ) (a : Site (box n g) → ℝ) :
    δ * (∑ σ, ‖u σ‖ ^ 2 * mode a σ ^ 2) ≤ 2 * (g+4) * ∑ i, (a i)^2 := by
  rw [← diagonal_mass]
  apply (h _ (mode_perp hg hu a)).trans
  refine ((mode_energy hu a).trans (dirichlet_le a)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (degree_bound n hg)
    (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _)

def windowCoeff (F : Finset Cell) (P : Period) (i : Site P) : ℝ :=
  if i.1 ∈ F.image (q P) then - spin i.2 else 0

theorem windowCoeff_mode {F : Finset Cell} (hF : Set.InjOn (q P) F) (σ : Config P) :
    mode (windowCoeff F P) σ = ∑ r ∈ F, stagger P σ r := by
  rw [mode, Fintype.sum_prod_type]
  calc
    _ = ∑ r : Cells P, if r ∈ F.image (q P) then spin (σ (r,false)) - spin (σ (r,true)) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ F.image (q P) <;> simp [windowCoeff, hr,
        show spin false = -1 from rfl, show spin true = 1 from rfl]; ring
    _ = _ := by rw [sum_ite_mem, univ_inter, sum_image hF]; rfl

theorem windowCoeff_sq {F : Finset Cell} (hF : Set.InjOn (q P) F) :
    ∑ i : Site P, (windowCoeff F P i)^2 = 2 * (F.card : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ r : Cells P, if r ∈ F.image (q P) then (2 : ℝ) else 0 := by
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ∈ F.image (q P) <;> norm_num [Fintype.sum_bool, windowCoeff, hr, spin]
    _ = _ := by rw [sum_ite_mem,univ_inter,sum_const,card_image_of_injOn hF,nsmul_eq_mul,mul_comm]

theorem Q_estimate (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (h : RayleighGap (box n g) u δ) {F : Finset Cell} (hn : F.Nonempty)
    (hf : Set.InjOn (q (box n g)) F) :
    δ * Q F (box n g) u ≤ (g+4) / (4 * (F.card : ℝ)) := by
  have h₁ := RayleighGap.mode_bound hg hu h (windowCoeff F (box n g))
  simp only [windowCoeff_sq hf, windowCoeff_mode hf] at h₁
  have hF : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  rw [Q, ← mul_div_assoc]
  apply (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 16*(F.card : ℝ)^2)).trans
  exact le_of_eq (by field_simp; ring)

theorem square_injective (m : ℕ) (h : Large P (2*m)) : Set.InjOn (q P) (square m) := by
  intro x hx y hy
  change x ∈ square m at hx
  change y ∈ square m at hy
  apply Pauli.Patch.q_inj h <;> simp [square, Pauli.Patch.Inside, abs_le] at * <;> omega

theorem UniformGap.window_bound (h : UniformGap g δ) (hω : Bulk g ω) (m : ℕ) :
    δ * moment ω (square m) ≤ (g+4) / (4 * ((square m).card : ℝ)) := by
  obtain ⟨N,u,hu⟩ := hω
  apply le_of_tendsto ((hu.moment_limit (square m)).const_mul δ)
  filter_upwards [hu.large (2*m)] with i hi
  exact Q_estimate (hu.1 i).1 (hu.1 i).ground (h _ _ (hu.1 i).ground)
    (square_nonempty m) (square_injective m hi)

theorem square_card_tendsto : Tendsto (fun m => ((square m).card : ℝ)) atTop atTop := by
  simp only [square_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

theorem bragg_nonneg (hω : Bulk g ω) : 0 ≤ bragg ω :=
  ge_of_tendsto (square_bragg hω) (Eventually.of_forall fun _ => moment_nonneg hω _)

theorem UniformGap.bragg_zero (h : UniformGap g δ) (hd : 0 < δ) (hω : Bulk g ω) :
    bragg ω = 0 := by
  apply le_antisymm _ (bragg_nonneg hω)
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [mul_zero]
  exact le_of_tendsto_of_tendsto ((square_bragg hω).const_mul δ)
    ((square_card_tendsto.const_mul_atTop (show (0:ℝ) < 4 by norm_num)).const_div_atTop (g+4))
    (Eventually.of_forall (h.window_bound hω))

theorem ordered_gapless (hg : g ∈ ordered) (hd : 0 < δ) : ¬ UniformGap g δ := by
  intro h
  obtain ⟨ω,hω⟩ := exists_bulk hg.1
  exact (hg.2 ω hω).ne (h.bragg_zero hd hω).symm

end Bilayer
