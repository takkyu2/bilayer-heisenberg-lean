module

public import Bilayer.Excitation
public import Bilayer.Patch

@[expose] public section
noncomputable section


/- Adapted for weighted bilayers from HoneycombLean/Ward/SpinWords.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Translation Pauli.Patch
open Pauli (act seed localFactor factor StringOp)

variable {P : Period} {n : ℕ} {u : Wave P}

def zflip (i : Site P) : Pauli.Operator (Site P) := act (seed i 2)

@[simp] theorem zflip_apply (i : Site P) (u : Wave P) (σ : Config P) :
    zflip i u σ = u (toggle i σ) := by
  have ht : Pauli.toggle (seed i 2) σ = toggle i σ := by
    funext j
    by_cases hj : j = i <;>
      simp [Pauli.toggle, seed, Pauli.axis, Pauli.unitLetter, toggle, hj]
  have hf : factor (seed i 2) σ = 1 := by
    apply prod_eq_one
    intro j _
    by_cases hj : j = i <;>
      simp [seed, hj, Pauli.axis, localFactor, Pauli.sign, Pauli.unitLetter]
  simp [zflip, ht, hf]

theorem zflip_adjoint (i : Site P) (u v : Wave P) :
    pairing u (zflip i v) = pairing (zflip i u) v := by
  apply Fintype.sum_equiv (toggleEquiv i)
  intro σ
  simp [toggleEquiv]

theorem zflip_total (hu : Neutral u) : ∑ i : Site P, zflip i u = 0 := by
  funext σ
  simpa only [Finset.sum_apply, zflip_apply, Pi.zero_apply] using hu σ

theorem act_commute (w : StringOp (Site P)) {i : Site P} (hi : w i = Pauli.unitLetter)
    (v : Wave P) : act w (zflip i v) = zflip i (act w v) := by
  funext σ
  have ht : toggle i (Pauli.toggle w σ) = Pauli.toggle w (toggle i σ) := by
    funext j
    by_cases hj : j = i <;>
      simp [Pauli.toggle, toggle, hj, hi, Pauli.unitLetter]
  have hf : factor w (toggle i σ) = factor w σ := by
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j = i <;> simp [toggle, hj, hi]
  simp only [Pauli.act_apply, zflip_apply, hf, ht]

def signs (w : StringOp (Vertex n)) : List (Cell × Bool) :=
  (univ.filter fun i => (w i).1).toList.map Subtype.val

def flips (w : StringOp (Vertex n)) : List (Cell × Bool) :=
  (univ.filter fun i => (w i).2).toList.map Subtype.val

def testWord (w : StringOp (Vertex n)) (x : Vertex n) : Word :=
  (signs w, x.val :: flips w)

variable (h : Large P (2*n)) (a : Cell)

theorem embed_project (i : Vertex n) :
    project P (translatedSite a i.val) = embed n P h (q P a) i := by
  simp [translatedSite, project]

theorem factor_embed (w : StringOp (Vertex n)) (σ : Config P) :
    (factor (Pauli.extend (embed n P h (q P a)) w) σ : ℂ) =
      (((((signs w).map (translatedSite a)).map (fun i =>
        spin (σ (project P i)))).prod : ℝ) : ℂ) := by
  let ι := embed n P h (q P a)
  have he : (∏ i, localFactor (w i) (σ (ι i))) = factor (Pauli.extend ι w) σ := by
    refine Fintype.prod_of_injective ι ι.injective _ _ ?_ ?_
    · intro i hi
      simp [Pauli.extend_out _ _ hi]
    · intro i
      simp
  rw [← he]
  simp only [signs, List.map_map, prod_map_toList, prod_filter, Complex.ofReal_prod,
    Int.cast_prod, Function.comp_apply, embed_project h]
  refine prod_congr rfl fun i _ => ?_
  change (localFactor (w i) (σ (ι i)) : ℂ) =
    ((if (w i).1 then spin (σ (ι i)) else 1 : ℝ) : ℂ)
  cases h₁ : (w i).1 <;> cases h₂ : σ (ι i) <;>
    simp [localFactor, Pauli.sign, spin, h₁]

theorem toggle_embed (w : StringOp (Vertex n)) (σ : Config P) :
    Pauli.toggle (Pauli.extend (embed n P h (q P a)) w) σ =
      flip P ((flips w).map (translatedSite a)) σ := by
  let ι := embed n P h (q P a)
  let T := univ.filter fun i => (w i).2
  have he : (((flips w).map (translatedSite a)).map (project P)) = T.toList.map ι := by
    simp only [flips, List.map_map]
    exact List.map_congr_left fun i _ => embed_project h a i
  funext i
  change xor (σ i) (Pauli.extend ι w i).2 =
    xor (σ i) (decide (Odd ((((flips w).map (translatedSite a)).map (project P)).count i)))
  rw [he]
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j,rfl⟩ := hi
    rw [Pauli.extend_mem, List.count_map_of_injective _ _ ι.injective]
    by_cases hj : (w j).2
    · rw [List.count_eq_one_of_mem (nodup_toList T) (by simp [T, hj])]
      simp [hj]
    · rw [List.count_eq_zero_of_not_mem (by simp [T, hj])]
      simp [hj]
  · have hn : i ∉ T.toList.map ι := fun hm =>
      let ⟨j, _, hj⟩ := List.mem_map.mp hm
      hi ⟨j,hj⟩
    rw [Pauli.extend_out _ _ hi, List.count_eq_zero_of_not_mem hn]
    simp [Pauli.unitLetter]

theorem testWord_action (w : StringOp (Vertex n)) (x : Vertex n) (u : Wave P) :
    act (Pauli.extend (embed n P h (q P a)) w) (zflip (embed n P h (q P a) x) u) =
      wordAction P (translatedWord a (testWord w x)) u := by
  funext σ
  simp only [Pauli.act_apply, zflip_apply, factor_embed h, toggle_embed h, wordAction,
    translatedWord, testWord, List.map_cons, flip_cons, embed_project h]

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Kernel.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Translation Pauli.Patch Matrix
open scoped Matrix
open Pauli (act seed torus StringOp)

variable {P : Period} {u : Wave P} {n : ℕ}

theorem pairing_sub_left (u v w : Wave P) :
    pairing (u - v) w = pairing u w - pairing v w := by
  rw [← pairing_conj, pairing_sub, map_sub, pairing_conj, pairing_conj]

theorem pairing_scale_left (u v : Wave P) (c : ℂ) :
    pairing (c • u) v = conj c * pairing u v := by
  rw [← pairing_conj, pairing_scale, map_mul, pairing_conj]

theorem pairing_sum {ι : Type} (s : Finset ι) (v : Wave P) (f : ι → Wave P) :
    pairing v (∑ i ∈ s, f i) = ∑ i ∈ s, pairing v (f i) := by
  simp only [pairing, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem pairing_sum_left {ι : Type} (s : Finset ι) (v : Wave P) (f : ι → Wave P) :
    pairing (∑ i ∈ s, f i) v = ∑ i ∈ s, pairing (f i) v := by
  rw [← pairing_conj, pairing_sum, map_sum]
  exact sum_congr rfl fun i _ => pairing_conj _ _

theorem pairing_re (u v : Wave P) : (pairing u v).re = (pairing v u).re := by
  rw [← pairing_conj, Complex.conj_re]

theorem H_excitation (u v : Wave P) :
    (torus P).H v = excitation P u *ᵥ v +
      ((energy P u : ℂ) / 2 - (weight P : ℂ) / 4) • v := by
  funext σ
  rw [Pauli.Bonds.H_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, excitation_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  change swapAction v σ / 2 - (∑ _r : Cells P, ∑ d, (P.w d : ℂ)) * v σ / 4 = _
  rw [weight, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum]
  ring

theorem ad_apply (u : Wave P) (A : Pauli.Operator (Site P)) (v : Wave P) :
    ((torus P).ad A) v = excitation P u *ᵥ A v - A (excitation P u *ᵥ v) := by
  change (torus P).H (A v) - A ((torus P).H v) = _
  rw [H_excitation u, H_excitation u v, map_add, map_smul, add_sub_add_right_eq_sub]

def adZ (i : Site P) (n : ℕ) : Pauli.Operator (Site P) :=
  (torus P).ad^[n] (zflip i)

theorem adZ_succ (u : Wave P) (i : Site P) (n : ℕ) (v : Wave P) :
    adZ i (n+1) v = excitation P u *ᵥ adZ i n v - adZ i n (excitation P u *ᵥ v) := by
  unfold adZ
  rw [Function.iterate_succ_apply', ad_apply u]

theorem adZ_ground (hu : Ground P u) (i : Site P) (n : ℕ) :
    adZ i n u = (excitation P u ^ n) *ᵥ zflip i u := by
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ n ih =>
    rw [adZ_succ u, excitation_ground hu, map_zero, sub_zero, ih, mulVec_mulVec, pow_succ']

theorem adZ_pairing (i : Site P) (n : ℕ) (v w : Wave P) :
    pairing v (adZ i n w) = (-1 : ℂ)^n * pairing (adZ i n v) w := by
  induction n generalizing v w with
  | zero =>
    rw [pow_zero, one_mul]
    exact zflip_adjoint _ _ _
  | succ n ih =>
    rw [adZ_succ v i n w, adZ_succ v i n v, pairing_sub, pairing_sub_left,
      pairing_adjoint, (excitation_hermitian P v).eq, ih, ih,
      pairing_adjoint _ (adZ i n v), (excitation_hermitian P v).eq, pow_succ]
    ring

/-- Twice the real double commutator in physical spin units, for odd n. -/
def kernel (u : Wave P) (n : ℕ) (i j : Site P) : ℝ :=
  (pairing (zflip i u) (adZ j n u)).re

theorem kernel_reverse (hn : Odd n) (u : Wave P) (i j : Site P) :
    kernel u n i j = -(pairing u (adZ j n (zflip i u))).re := by
  rw [kernel, adZ_pairing, hn.neg_one_pow, neg_one_mul, Complex.neg_re, pairing_re]

theorem kernel_sum (hu : Neutral u) (j : Site P) (n : ℕ) :
    ∑ i, kernel u n i j = 0 := by
  simp only [kernel, ← Complex.re_sum]
  rw [← pairing_sum_left univ (adZ j n u) (fun i => zflip i u), zflip_total hu,
    pairing_zero_left, Complex.zero_re]

theorem adZ_patch {g : ℝ} (hf : Pauli.Patch.Fits P g) (h : Large P (2*n)) (a : Cells P) (b : Bool) :
    (2 : ℂ)^n • adZ (a,b) n =
      ∑ w : StringOp (Vertex n),
        ((graph g n).table (root n b) 2 n w : ℂ) • act (Pauli.extend (embed n P h a) w) := by
  rw [← Pauli.Patch.realize_table _ _ hf, Pauli.Bonds.realize_table]
  rfl

theorem adZ_out {g : ℝ} (hf : Pauli.Patch.Fits P g) (h : Large P (2*n)) (a : Cells P) (b : Bool) {i : Site P}
    (hi : i ∉ Set.range (embed n P h a)) (v : Wave P) :
    adZ (a,b) n (zflip i v) = zflip i (adZ (a,b) n v) := by
  suffices ((2 : ℂ)^n • adZ (a,b) n) (zflip i v) =
      zflip i (((2 : ℂ)^n • adZ (a,b) n) v) by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul] at this
    exact (smul_right_injective _ (pow_ne_zero _ (by norm_num) : (2 : ℂ)^n ≠ 0)) this
  rw [adZ_patch hf h, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    act_commute _ (Pauli.extend_out _ _ hi)]

theorem kernel_out {g : ℝ} (hf : Pauli.Patch.Fits P g) (h : Large P (2*n)) (hn : Odd n) (a : Cells P) (b : Bool) {i : Site P}
    (hi : i ∉ Set.range (embed n P h a)) (u : Wave P) :
    kernel u n i (a,b) = 0 := by
  have hk := kernel_reverse hn u i (a,b)
  rw [adZ_out hf h a b hi, zflip_adjoint, ← kernel] at hk
  linarith

end Bilayer.Ward


/- Adapted for weighted bilayers from HoneycombLean/Ward/LocalKernel.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Translation Pauli.Patch
open Pauli (act l1 StringOp)

variable {g : ℝ} {P : Period} {n : ℕ} {u : Wave P} {ω : State}

def localKernel (g : ℝ) (ω : State) (n : ℕ) (b : Bool) (x : Vertex n) : ℝ :=
  -(∑ w : StringOp (Vertex n), ((graph g n).table (root n b) 2 n w : ℝ) *
    (ω (testWord w x)).re) / 2^n

theorem localKernel_continuous (g : ℝ) (n : ℕ) (b : Bool) (x : Vertex n) :
    Continuous (fun ω => localKernel g ω n b x) := by
  unfold localKernel
  fun_prop

theorem localKernel_linear (ω φ : State) (s t : ℝ) (n : ℕ) (b : Bool) (x : Vertex n) :
    localKernel g (s • ω + t • φ) n b x =
      s * localKernel g ω n b x + t * localKernel g φ n b x := by
  simp only [localKernel, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, mul_add, sum_add_distrib, ← mul_div_assoc, mul_neg, mul_sum]
  simp only [mul_left_comm s, mul_left_comm t]
  ring

theorem kernel_embed_raw (hf : Pauli.Patch.Fits P g) (h : Large P (2*n)) (hn : Odd n) (u : Wave P)
    (a : Cell) (b : Bool) (x : Vertex n) :
    kernel u n (embed n P h (q P a) x) (q P a,b) =
      localKernel g (localState P u ∘ translatedWord a) n b x := by
  let v := zflip (embed n P h (q P a) x) u
  have hp := congrArg (fun A : Pauli.Operator (Site P) => (pairing u (A v)).re)
    (adZ_patch hf h (q P a) b)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, pairing_sum, pairing_scale,
    Complex.re_sum, v, testWord_action, ← wordAction_pairing] at hp
  have hp' : (2:ℝ)^n * (pairing u (adZ (q P a,b) n v)).re =
      ∑ w : StringOp (Vertex n), ((graph g n).table (root n b) 2 n w : ℝ) *
        (localState P u (translatedWord a (testWord w x))).re := by
    simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      v] using hp
  rw [kernel_reverse hn, localKernel]
  simp only [Function.comp_apply, ← hp']
  change -(pairing u (adZ (q P a,b) n v)).re = _
  field_simp

theorem kernel_embed {N : ℕ} {u : Wave (box N g)} (hf : Pauli.Patch.Fits (box N g) g)
    (h : Large (box N g) (2*n)) (hn : Odd n) (hu : Selected N g u)
    (a : Cell) (b : Bool) (x : Vertex n) :
    kernel u n (embed n (box N g) h (q (box N g) a) x) (q (box N g) a,b) =
      localKernel g (localState (box N g) u) n b x := by
  rw [kernel_embed_raw hf h hn]
  have he : localState (box N g) u ∘ translatedWord a = localState (box N g) u :=
    funext (local_shift hu a)
  rw [he]

theorem localKernel_sum {N : ℕ} {u : Wave (box N g)} (hf : Pauli.Patch.Fits (box N g) g)
    (h : Large (box N g) (2*n)) (hn : Odd n) (hu : Selected N g u) (b : Bool) :
    ∑ x : Vertex n, localKernel g (localState (box N g) u) n b x = 0 := by
  rw [← kernel_sum hu.2.1.2.1 (q (box N g) 0,b) n]
  exact Fintype.sum_of_injective _ (embed n (box N g) h (q (box N g) 0)).injective _ _
    (fun _ hi => kernel_out hf h hn _ _ hi u) (fun x => (kernel_embed hf h hn hu 0 b x).symm)

theorem localKernel_sum_bulk (hω : Bulk g ω) (hn : Odd n) (b : Bool) :
    ∑ x : Vertex n, localKernel g ω n b x = 0 := by
  obtain ⟨N,u,ha⟩ := hω
  have h := tendsto_finsetSum univ fun x _ =>
    ((localKernel_continuous g n b x).tendsto ω).comp ha.2.2
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [ha.large (2*n), ha.2.1.eventually (eventually_gt_atTop 0)] with i hi hN
  exact (localKernel_sum (box_fits g hN) hi hn (ha.1 i) b).symm

theorem patch_degreeFive (g : ℝ) (n : ℕ) : (graph g n).DegreeFive := by
  intro i
  suffices ((graph g n).star i).card ≤ (univ : Finset (Fin 5)).card by simpa
  refine card_le_card_of_injOn (fun e : Edge n => e.val.2) (by simp [Set.MapsTo]) ?_
  rintro ⟨⟨s, a⟩,hs⟩ he ⟨⟨t,d⟩,ht⟩ hf h
  change a = d at h
  subst d
  rcases ((graph g n).mem_star.mp he) with h₁ | h₁ <;>
    rcases ((graph g n).mem_star.mp hf) with h₂ | h₂ <;>
    have h₃ := congrArg Subtype.val (h₁.trans h₂.symm) <;>
    simp [graph] at h₃ <;> subst t <;> rfl

def exchangeBound (g : ℝ) := |g| + 1

theorem exchangeBound_pos (g : ℝ) : 0 < exchangeBound g := by unfold exchangeBound; positivity

theorem patch_weight {n : ℕ} (g : ℝ) (e : Edge n) : |(graph g n).coeff e| ≤ exchangeBound g := by
  change |bondCost g e.val.2| ≤ exchangeBound g
  unfold bondCost exchangeBound
  split
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self g).trans (by linarith)) (by positivity)
  · rw [abs_one]
    linarith [abs_nonneg g]

theorem table_growth (g : ℝ) (n : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ n) :
    (l1 ((graph g n).table (root n b) 2 k) : ℝ) ≤ (10 * exchangeBound g * ((n:ℝ)+1))^k := by
  induction k with
  | zero => simp [l1, Pauli.Bonds.table, apply_ite abs]
  | succ k ih =>
    have hs := exchangeBound_pos g
    have h := (graph g n).table_bound (patch_degreeFive g n) hs.le (patch_weight g)
      (root n b) 2 k
    rw [pow_succ']
    apply h.trans
    refine mul_le_mul ?_ (ih (by omega)) (Pauli.l1_nonneg _) (by positivity)
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hk
    nlinarith [mul_le_mul_of_nonneg_left hkn hs.le]

theorem localKernel_bound (hω : Bulk g ω) (n : ℕ) (b : Bool) (x : Vertex n) :
    |localKernel g ω n b x| ≤ (10 * exchangeBound g * ((n:ℝ)+1))^n := by
  rw [localKernel, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply le_trans (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (table_growth g n b n le_rfl)
  rw [l1]
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
    (hω.norm_le _))

theorem vertex_card (n : ℕ) :
    Fintype.card (Vertex n) ≤ 2 * (2*n+1)^2 := by
  let I := Icc (-(n:ℤ)) (n:ℤ)
  have h : Fintype.card (Vertex n) ≤ ((I ×ˢ I) ×ˢ (univ : Finset Bool)).card := by
    rw [← card_univ]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i _
    simp only [Finset.mem_coe, mem_product, I, mem_Icc, mem_univ, and_true]
    exact ⟨abs_le.mp i.property.1, abs_le.mp i.property.2⟩
  have hI : I.card = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [card_product, card_product, hI, card_univ, Fintype.card_bool] at h
  convert h using 1
  ring

end Bilayer.Ward
