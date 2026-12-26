module

public import Bilayer.Series

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Pauli/Operators.lean (Apache-2.0). -/


/-!
# Representation on finite spin configurations

This file connects the weighted recurrence to an actual operator commutator.
It fixes the ordering, the sign of the Y coupling and both factors of two.
-/


open Finset

namespace Bilayer.Pauli


noncomputable section

variable {V E : Type}

abbrev Ket (V : Type) := (V → Bool) → ℂ
abbrev Operator (V : Type) := Module.End ℂ (Ket V)

def toggle (w : StringOp V) (σ : V → Bool) : V → Bool :=
  fun i => xor (σ i) (w i).2

def localFactor (w : Letter) (b : Bool) : ℤ := sign (w.1 && !b)

theorem localFactor_mul (u v : Letter) (b : Bool) :
    localFactor u b * localFactor v (xor b u.2) =
    crossSign u v * localFactor (combine u v) b := by
  revert u v b
  decide +kernel

@[simp] theorem localFactor_unit (b : Bool) : localFactor unitLetter b = 1 := by
  rfl

variable [Fintype V]

def factor (w : StringOp V) (σ : V → Bool) : ℤ := ∏ i, localFactor (w i) (σ i)

def phase (u v : StringOp V) : ℤ := ∏ i, crossSign (u i) (v i)

theorem factor_mul (u v : StringOp V) (σ : V → Bool) :
    factor u σ * factor v (toggle u σ) = phase u v * factor (multiply u v) σ := by
  unfold factor phase
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => localFactor_mul _ _ _

def act (w : StringOp V) : Operator V where
  toFun ψ σ := (factor w σ : ℂ) * ψ (toggle w σ)
  map_add' ψ φ := by ext σ; simp [mul_add]
  map_smul' z ψ := by ext σ; simp [mul_left_comm]

@[simp] theorem act_apply (w : StringOp V) (ψ : Ket V) (σ : V → Bool) :
    act w ψ σ = (factor w σ : ℂ) * ψ (toggle w σ) := rfl

theorem act_mul (u v : StringOp V) :
    act u * act v = (phase u v : ℂ) • act (multiply u v) := by
  apply LinearMap.ext
  intro ψ
  funext σ
  have ht : toggle v (toggle u σ) = toggle (multiply u v) σ := by
    ext i
    simp [toggle, multiply, combine]
  simp only [mul_apply_eq_comp, act_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, ← Int.cast_mul, factor_mul, ht]

variable [DecidableEq V]

def realize (p : Expansion V) : Operator V := ∑ w, (p w : ℂ) • act w

namespace Bonds

variable (g : Bonds V E)

private theorem pair_prod {M : Type} [CommMonoid M] (e : E) (a : Fin 3)
    (f : V → Letter → M) (h : ∀ i, f i unitLetter = 1) :
    ∏ i, f i (g.pair e a i) =
      f (g.src e) (axis a) * f (g.dst e) (axis a) := by
  rw [← prod_subset (subset_univ {g.src e, g.dst e}) ?_, prod_pair (g.distinct e)]
  · simp [pair]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [pair, hi, h]

theorem factor_pair (e : E) (a : Fin 3) (σ : V → Bool) :
    factor (g.pair e a) σ = localFactor (axis a) (σ (g.src e)) *
      localFactor (axis a) (σ (g.dst e)) :=
  g.pair_prod e a (fun i u => localFactor u (σ i)) fun _ => rfl

theorem phase_pair_left (e : E) (a : Fin 3) (w : StringOp V) :
    phase (g.pair e a) w = crossSign (axis a) (w (g.src e)) *
      crossSign (axis a) (w (g.dst e)) :=
  g.pair_prod e a (fun i u => crossSign u (w i)) fun _ => rfl

theorem phase_pair_right (e : E) (a : Fin 3) (w : StringOp V) :
    phase w (g.pair e a) = crossSign (w (g.src e)) (axis a) *
      crossSign (w (g.dst e)) (axis a) :=
  g.pair_prod e a (fun i u => crossSign (w i) u) fun i => by
    simp [crossSign, unitLetter, sign]

theorem kick_action (e : E) (a : Fin 3) (w : StringOp V) :
    (((g.coeff e : ℂ) * (coupling a : ℂ)) • act (g.pair e a)) * act w -
    act w * (((g.coeff e : ℂ) * (coupling a : ℂ)) • act (g.pair e a)) =
    (2 * (g.weight w e a : ℂ)) • act (multiply (g.pair e a) w) := by
  have hm : multiply w (g.pair e a) = multiply (g.pair e a) w := by
    ext i <;> simp [multiply, combine, Bool.xor_comm]
  rw [smul_mul_assoc, mul_smul_comm, act_mul, act_mul, hm, smul_smul, smul_smul,
    ← sub_smul, phase_pair_left, phase_pair_right, weight]
  congr 1
  have h := congrArg (fun z : ℤ => (z : ℂ)) (kick_twice a (w (g.src e)) (w (g.dst e)))
  push_cast at h ⊢
  linear_combination -(g.coeff e : ℂ) * h

variable [Fintype E]

/-- Four times the exchange Hamiltonian. -/
def fourH : Operator V := ∑ e, ∑ a, ((g.coeff e : ℂ) * (coupling a : ℂ)) • act (g.pair e a)

/-- Hamiltonian in units of J. -/
def H : Operator V := (4 : ℂ)⁻¹ • g.fourH

theorem realize_advance_sum (p : Expansion V) :
    realize (g.advance p) =
      ∑ w, ∑ e, ∑ a, ((p w : ℂ) * (g.weight w e a : ℂ)) •
        act (multiply (g.pair e a) w) := by
  simp only [realize, advance, Complex.ofReal_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (multiply (g.pair e a) w)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem commutator_table (p : Expansion V) :
    g.fourH * realize p - realize p * g.fourH = (2 : ℂ) • realize (g.advance p) := by
  rw [realize_advance_sum, realize, mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun w _ => ?_
  erw [mul_smul_comm, smul_mul_assoc, ← smul_sub, fourH, sum_mul, mul_sum,
    ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mul, mul_sum, ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [kick_action, smul_smul, smul_smul, mul_left_comm]

theorem realize_advance (p : Expansion V) :
    realize (g.advance p) = (2 : ℂ) • (g.H * realize p - realize p * g.H) := by
  erw [H, smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_table, smul_smul, smul_smul]
  norm_num

def ad (O : Operator V) : Operator V := g.H * O - O * g.H

theorem realize_table (r : V) (a : Fin 3) (n : ℕ) :
    realize (g.table r a n) = (2 : ℂ)^n • (g.ad^[n] (act (seed r a))) := by
  induction n with
  | zero =>
    rw [table, realize, sum_eq_single (seed r a)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  | succ n ih =>
    rw [table, realize_advance, ih, Function.iterate_succ_apply', ad,
      mul_smul_comm, smul_mul_assoc]
    erw [← smul_sub, smul_smul, pow_succ']

end Bonds

end
end Bilayer.Pauli

/- Adapted for weighted bilayers from HoneycombLean/Pauli/Embedding.lean (Apache-2.0). -/


/-!
# Locality of the exact tables

An embedding of patches need only map every bond touching a possible cover
before the last commutator. Extra target bonds then contribute zero. We
compare sums against arbitrary test functions before passing to operators.
-/


open Finset

namespace Bilayer.Pauli


noncomputable section

variable {V V' E E' : Type}

/-- Extend a finite Pauli word by identities outside the patch. -/
def extend (ι : V ↪ V') (w : StringOp V) : StringOp V' :=
  Function.extend ι w (fun _ => unitLetter)

@[simp] theorem extend_mem (ι : V ↪ V') (w : StringOp V) (i : V) :
    extend ι w (ι i) = w i := ι.injective.extend_apply _ _ _

theorem extend_out (ι : V ↪ V') (w : StringOp V) {i : V'} (h : i ∉ Set.range ι) :
    extend ι w i = unitLetter := Function.extend_apply' _ _ _ h

theorem extend_mul (ι : V ↪ V') (v w : StringOp V) :
    extend ι (multiply v w) = multiply (extend ι v) (extend ι w) := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hi
    simp [multiply]
  · rw [extend_out _ _ hi, multiply, extend_out _ _ hi, extend_out _ _ hi]
    rfl

theorem extend_supported (ι : V ↪ V') {S : Finset V} {w : StringOp V} (hw : Supported w S) :
    Supported (extend ι w) (S.map ι) := by
  intro i hi
  by_cases h : i ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := h
    rw [extend_mem, hw i (by simpa using hi)]
  · exact extend_out _ _ h

variable [DecidableEq V] [DecidableEq V']

theorem extend_seed (ι : V ↪ V') (r : V) (a : Fin 3) :
    extend ι (seed r a) = seed (ι r) a := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hi
    simp [seed]
  · rw [extend_out _ _ hi, seed, ite_eq_right]
    exact fun h => hi ⟨r, h.symm⟩

namespace Bonds

variable (g : Bonds V E) (G : Bonds V' E')
variable (ι : V ↪ V') (κ : E ↪ E')
variable (hs : ∀ e, G.src (κ e) = ι (g.src e)) (ht : ∀ e, G.dst (κ e) = ι (g.dst e))

include hs ht in
theorem extend_pair (e : E) (a : Fin 3) :
    extend ι (g.pair e a) = G.pair (κ e) a := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := hi
    simp [pair, hs, ht]
  · rw [extend_out _ _ hi, pair, hs, ht, ite_eq_right]
    rintro (h | h) <;> exact hi ⟨_, h.symm⟩

variable [Fintype V] [Fintype E]

omit [DecidableEq V'] in
theorem advance_test (p : Expansion V) (f : StringOp V → ℝ) :
    ∑ y, g.advance p y * f y =
    ∑ w, p w * ∑ e, ∑ a, g.weight w e a * f (multiply (g.pair e a) w) := by
  simp only [advance, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (multiply (g.pair e a) w)]
  · simp [mul_assoc]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

variable [Fintype V'] [Fintype E'] [DecidableEq E] [DecidableEq E']
variable (r : V) (a : Fin 3)

/-- All bonds at the growing interior must be included. Boundary vertices
at the last step have no such requirement. -/
def FullOn (n : ℕ) : Prop :=
  ∀ k < n, ∀ S, g.Growth r k S → ∀ i ∈ S, ∀ e ∈ G.star (ι i), e ∈ Set.range κ

variable (hwgt : ∀ e, G.coeff (κ e) = g.coeff e)

include hs ht hwgt in
theorem table_test (n : ℕ) (hc : g.FullOn G ι κ r n) (f : StringOp V' → ℝ) :
    ∑ y, G.table (ι r) a n y * f y =
    ∑ w, g.table r a n w * f (extend ι w) := by
  induction n generalizing f with
  | zero =>
    simp [table, ite_mul, extend_seed]
  | succ n ih =>
    rw [table, table, G.advance_test, ih (fun k hk => hc k (by omega))]
    rw [g.advance_test _ (fun w => f (extend ι w))]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : g.table r a n w = 0
    · simp [hw]
    obtain ⟨S, hg, hwS⟩ := g.support_growth r a hw
    congr 1
    rw [← sum_subset (subset_univ (univ.map κ)) ?_, sum_map]
    · refine sum_congr rfl fun e _ => ?_
      simp [weight, hs, ht, hwgt, extend_mul, g.extend_pair G ι κ hs ht]
    · intro e _ he
      have hn : e ∉ G.incident (S.map ι) := by
        intro he'
        obtain ⟨i, hi, he''⟩ := mem_biUnion.mp he'
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        obtain ⟨e', h⟩ := hc n (by omega) S hg j hj e he''
        exact he (mem_map.mpr ⟨_, mem_univ _, h⟩)
      simp [G.weight_vanish (extend_supported ι hwS) hn]

include hs ht hwgt in
theorem table_push (n : ℕ) (hc : g.FullOn G ι κ r n) (y : StringOp V') :
    G.table (ι r) a n y =
    ∑ w, if extend ι w = y then g.table r a n w else 0 := by
  simpa [mul_ite] using
    g.table_test G ι κ hs ht r a hwgt n hc (fun z => if z = y then 1 else 0)

include hs ht hwgt in
theorem realize_push (n : ℕ) (hc : g.FullOn G ι κ r n) :
    realize (G.table (ι r) a n) =
      ∑ w, (g.table r a n w : ℂ) • act (extend ι w) := by
  simp only [realize, g.table_push G ι κ hs ht r a hwgt n hc, Complex.ofReal_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (extend ι w)]
  · rw [ite_eq_left rfl]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

include hs ht hwgt in
theorem l1_push (n : ℕ) (hc : g.FullOn G ι κ r n) :
    l1 (G.table (ι r) a n) ≤ l1 (g.table r a n) := by
  simp only [l1, g.table_push G ι κ hs ht r a hwgt n hc]
  refine (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  simp [apply_ite (abs : ℝ → ℝ)]

end Bonds
end

end Bilayer.Pauli

/- Adapted for weighted bilayers from HoneycombLean/Pauli/Exchange.lean (Apache-2.0). -/


/-!
# Exchange normalization for the torus

The Pauli Hamiltonian used by the series is exactly half the swap
Hamiltonian from the ground-state definition, less one quarter per bond weighted by its exchange.
-/


open Finset

namespace Bilayer.Pauli


noncomputable section
open Classical
open scoped ComplexConjugate

namespace Bonds

variable {V E : Type} [DecidableEq V] [Fintype V] (g : Bonds V E)

def flipBoth (e : E) (σ : V → Bool) : V → Bool := fun i =>
  if i = g.src e ∨ i = g.dst e then !σ i else σ i

omit [Fintype V] in
theorem toggle_first (e : E) (σ : V → Bool) :
    toggle (g.pair e 0) σ = σ := by
  funext i
  unfold toggle pair
  split <;> simp [axis, unitLetter]

omit [Fintype V] in
theorem toggle_second (e : E) (σ : V → Bool) :
    toggle (g.pair e 1) σ = g.flipBoth e σ := by
  funext i
  unfold toggle pair flipBoth
  split <;> simp [axis, unitLetter]

omit [Fintype V] in
theorem toggle_third (e : E) (σ : V → Bool) :
    toggle (g.pair e 2) σ = g.flipBoth e σ := by
  funext i
  unfold toggle pair flipBoth
  split <;> simp [axis, unitLetter]

omit [Fintype V] in
theorem exchange_eq (e : E) (σ : V → Bool) :
    σ ∘ Equiv.swap (g.src e) (g.dst e) =
    if σ (g.src e) = σ (g.dst e) then σ else g.flipBoth e σ := by
  funext i
  rw [Function.comp_apply, Equiv.swap_apply_def, ite_apply]
  by_cases hs : i = g.src e
  · subst i
    cases hi : σ (g.src e) <;> cases hj : σ (g.dst e) <;> simp [hi, hj, flipBoth]
  by_cases hd : i = g.dst e
  · subst i
    cases hi : σ (g.src e) <;> cases hj : σ (g.dst e) <;> simp [hi, hj, hs, flipBoth]
  · simp [hs, hd, flipBoth]

theorem exchange_apply (e : E) (ψ : Ket V) (σ : V → Bool) :
    (∑ a, (coupling a : ℂ) • act (g.pair e a)) ψ σ =
      2 * ψ (σ ∘ Equiv.swap (g.src e) (g.dst e)) - ψ σ := by
  rw [Fin.sum_univ_three, exchange_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, act_apply, factor_pair, toggle_first, toggle_second, toggle_third]
  cases hi : σ (g.src e) <;> cases hj : σ (g.dst e) <;>
    norm_num [coupling, axis, localFactor, sign] <;> ring

variable [Fintype E]

theorem fourH_apply (ψ : Ket V) (σ : V → Bool) :
    g.fourH ψ σ = ∑ e, (g.coeff e : ℂ) * (2 * ψ (σ ∘ Equiv.swap (g.src e) (g.dst e)) - ψ σ) := by
  rw [fourH, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  simp only [← smul_smul, ← smul_sum, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, g.exchange_apply]

theorem H_apply (ψ : Ket V) (σ : V → Bool) :
    g.H ψ σ = ((∑ e, (g.coeff e : ℂ) * ψ (σ ∘ Equiv.swap (g.src e) (g.dst e))) / 2 -
      (∑ e, (g.coeff e : ℂ)) * ψ σ / 4) := by
  rw [H, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, fourH_apply,
    sum_mul, div_eq_mul_inv, div_eq_mul_inv, sum_mul, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  ring

theorem taylor_table (r : V) (a : Fin 3) (n : ℕ) :
    ((4 : ℂ) ^ n * n.factorial)⁻¹ • realize (g.table r a n) =
     ((2 : ℂ) ^ n * n.factorial)⁻¹ • (g.ad^[n] (act (seed r a))) := by
  rw [realize_table, smul_smul]
  congr 1
  rw [show (4 : ℂ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
  have hn : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  field_simp

end Bonds

end
end Bilayer.Pauli
