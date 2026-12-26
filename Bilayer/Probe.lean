module

public import Bilayer.Kernel

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Ward/Waves.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

theorem Bilayer.Large.mono {P : Period} {k n : ℕ} (h : Large P n) (hk : k ≤ n) :
    Large P k := by
  intro v hv hw
  exact h v (by omega) (by omega)

namespace Bilayer.Ward

open Translation Matrix
open scoped Matrix

variable {P : Period} {u : Wave P}

abbrev Position := Cell × Bool

def window (m : ℕ) : Finset Position := square m ×ˢ univ

@[simp] theorem mem_window {m : ℕ} {i : Position} : i ∈ window m ↔ i.1 ∈ square m := by
  simp [window]

def chargeVector (P : Period) (u : Wave P) (W : Finset Position) (f : Position → ℂ) : Wave P :=
  ∑ i ∈ W, (f i / 2) • zflip (project P i) u

def wave (α : ℝ × ℝ) (p : ℝ) (i : Position) : ℂ :=
  Complex.exp (Complex.I * ↑(p * phase α i.1 i.2))

theorem density_eq (P : Period) (u : Wave P) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) :
    density P u α p m = chargeVector P u (window m) (wave α p) := by
  funext σ
  unfold chargeVector window
  rw [Finset.sum_apply, sum_product]
  simp only [density, wave, Pi.smul_apply, smul_eq_mul, zflip_apply, flip_single,
    div_mul_eq_mul_div]

theorem wave_pair (α : ℝ × ℝ) (p : ℝ) (i j : Position) :
    conj (wave α p i) * wave α p j =
      Complex.exp (↑(p * (phase α j.1 j.2 - phase α i.1 i.2)) * Complex.I) := by
  rw [wave, wave, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

theorem wave_pair_sum (α : ℝ × ℝ) (p : ℝ) (i j : Position) :
    conj (wave α p i) * wave α p j + conj (wave α (-p) i) * wave α (-p) j =
      2 * (Real.cos (p * (phase α i.1 i.2 - phase α j.1 j.2)) : ℂ) := by
  rw [wave_pair, wave_pair, Complex.exp_mul_I, Complex.exp_mul_I, neg_mul, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← neg_sub (phase α j.1 j.2),
    mul_neg, Real.cos_neg]
  ring

def complexKernel (u : Wave P) (n : ℕ) (i j : Site P) : ℂ :=
  pairing (zflip i u) (adZ j n u)

theorem charge_energy (hu : Ground P u) (W : Finset Position) (f : Position → ℂ) (n : ℕ) :
    energyMoment P u (chargeVector P u W f) n =
      ∑ j ∈ W, ∑ i ∈ W, (conj (f i) * f j *
        complexKernel u n (project P i) (project P j)).re / 4 := by
  rw [energyMoment, chargeVector, Matrix.mulVec_sum, pairing_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pairing_sum_left, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_scale_left, Matrix.mulVec_smul, pairing_scale, ← adZ_ground hu,
    map_div₀, map_ofNat, complexKernel]
  rw [show ∀ x y z : ℂ, x/2 * (y/2 * z) = x * y * z / 4 from fun x y z => by ring]
  simp

def waveMoment (ω : Position → Position → ℝ) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ window m, ∑ i ∈ window m,
    Real.cos (p * (phase α i.1 i.2 - phase α j.1 j.2)) * ω i j) /
      (4 * ((square m).card : ℝ) * p^2)

theorem responseMoment_wave (hu : Ground P u) (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) :
    responseMoment P u α p m k =
      waveMoment (fun i j => kernel u (2*k+1) (project P i) (project P j)) α p m := by
  rw [responseMoment, density_eq, density_eq, charge_energy hu, charge_energy hu, waveMoment,
    ← sum_add_distrib]
  rw [show ∀ x y z : ℝ, x / (4 * y * z) = (x / 2) / (2 * y * z) from fun x y z => by ring]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_div, ← Complex.add_re, ← add_mul, wave_pair_sum, mul_assoc, ← Complex.ofReal_ofNat,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  unfold complexKernel kernel
  ring

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Probe.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Translation Pauli.Patch

variable {P : Period} {u : Wave P} {m n : ℕ} {ω : State} {g₀ : ℝ}

def overlap (m : ℕ) (x : Cell) : ℝ :=
  (((square m).filter fun a => a + x ∈ square m).card : ℝ) / (square m).card

theorem square_card_real (m : ℕ) : 0 < ((square m).card : ℝ) := by
  rw [square_card]
  positivity

theorem overlap_nonneg (m : ℕ) (x : Cell) : 0 ≤ overlap m x := by
  unfold overlap
  positivity

theorem overlap_le (m : ℕ) (x : Cell) : overlap m x ≤ 1 := by
  rw [overlap, div_le_iff₀ (square_card_real m), one_mul]
  exact_mod_cast card_filter_le _ _

theorem overlap_tendsto (x : Cell) : Tendsto (fun m => overlap m x) atTop (𝓝 1) := by
  have he (m : ℕ) : overlap m x = 1 -
      (((square m).map (Equiv.addLeft x).toEmbedding \ square m).card : ℝ) / (square m).card := by
    have hc := card_inter_add_card_sdiff ((square m).map (Equiv.addLeft x).toEmbedding) (square m)
    rw [← filter_mem_eq_inter, filter_map, card_map, card_map] at hc
    simp only [Function.comp_def, Equiv.coe_toEmbedding, Equiv.coe_addLeft, add_comm x] at hc
    rw [overlap, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, hc]
    exact div_self (square_card_real m).ne'
  simp_rw [he]
  simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub (square_folner.2 x)

def displacement (α : ℝ × ℝ) (b : Bool) (i : Position) : ℝ :=
  phase α i.1 i.2 - phase α 0 b

theorem phase_shift (α : ℝ × ℝ) (a : Cell) (b : Bool) (i : Position) :
    phase α (translatedSite a i).1 (translatedSite a i).2 - phase α a b =
      displacement α b i := by
  rcases i with ⟨r,c⟩
  cases c <;> cases b <;> simp [translatedSite, displacement, phase] <;> ring

theorem inside_window {i : Position} (hi : i ∈ window m) : Inside m i.1 := by
  simp [window, square, Inside, abs_le] at *
  omega

theorem position_eq (h : Large P (2*(m+n))) {a : Cell} (ha : a ∈ square m)
    {i : Position} (hi : i ∈ window m) (x : Vertex n) :
    project P i = embed n P (h.mono (by omega)) (q P a) x ↔ i = translatedSite a x.val := by
  constructor
  · intro he
    have hx : Inside (m+n) (a+x.val.1) := by
      have h₁ := x.property
      simp [square, Inside, abs_le] at ha h₁ ⊢
      omega
    have hq : q P i.1 = q P (a+x.val.1) := by
      rw [map_add]
      exact congrArg Prod.fst he
    exact Prod.ext (q_inj h ((inside_window hi).mono (by omega)) hx hq)
      (congrArg (fun i : Site P => i.2) he)
  · rintro rfl
    exact embed_project _ _ _

theorem kernel_indicator (hf : Pauli.Patch.Fits P g₀) (h : Large P (2*(m+n))) (hn : Odd n) (u : Wave P)
    {a : Cell} (ha : a ∈ square m) (b : Bool) {i : Position} (hi : i ∈ window m) :
    kernel u n (project P i) (q P a,b) = ∑ x : Vertex n,
      if i = translatedSite a x.val then
        localKernel g₀ (localState P u ∘ translatedWord a) n b x else 0 := by
  let h' : Large P (2*n) := h.mono (by omega)
  let ι := embed n P h' (q P a)
  by_cases hr : project P i ∈ Set.range ι
  · obtain ⟨x,hx⟩ := hr
    rw [sum_eq_single x, ite_eq_left ((position_eq h ha hi x).mp hx.symm), ← hx]
    · exact kernel_embed_raw hf h' hn u a b x
    · intro y _ hne
      rw [ite_eq_right (fun hy => hne (ι.injective (((position_eq h ha hi y).mpr hy).symm.trans
        hx.symm)))]
    · simp
  · rw [kernel_out hf h' hn _ _ hr]
    exact (sum_eq_zero fun x _ => ite_eq_right (fun he =>
      hr ⟨x, ((position_eq h ha hi x).mpr he).symm⟩)).symm

def packetSum (g₀ : ℝ) (ω : State) (α : ℝ × ℝ) (p : ℝ) (m n : ℕ) : ℝ :=
  ∑ a ∈ square m, ∑ b : Bool, ∑ x : Vertex n,
    if a + x.val.1 ∈ square m then
      Real.cos (p * displacement α b x.val) *
        localKernel g₀ (ω ∘ translatedWord a) n b x else 0

theorem packetSum_eq (hf : Pauli.Patch.Fits P g₀) (h : Large P (2*(m+n))) (hn : Odd n) (u : Wave P)
    (α : ℝ × ℝ) (p : ℝ) :
    (∑ j ∈ window m, ∑ i ∈ window m,
      Real.cos (p * (phase α i.1 i.2 - phase α j.1 j.2)) *
        kernel u n (project P i) (project P j)) =
      packetSum g₀ (localState P u) α p m n := by
  conv_lhs => arg 1; unfold window
  rw [sum_product, packetSum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  simp_rw [show project P (a,b) = (q P a,b) from rfl]
  have he (i : Position) (hi : i ∈ window m) := kernel_indicator hf h hn u ha b hi
  rw [sum_congr rfl (fun i hi => congrArg (fun z => Real.cos (p *
    (phase α i.1 i.2 - phase α a b)) * z) (he i hi))]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_window, phase_shift]
  rfl

def probeMoment (g₀ : ℝ) (ω : State) (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) : ℝ :=
  (∑ b : Bool, ∑ x : Vertex (2*k+1), overlap m x.val.1 *
      (Real.cos (p * displacement α b x.val) * localKernel g₀ ω (2*k+1) b x)) / (4*p^2)

theorem packetSum_invariant (g₀ : ℝ) (ht : ∀ a w, ω (translatedWord a w) = ω w)
    (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) :
    packetSum g₀ ω α p m (2*k+1) / (4 * ((square m).card : ℝ) * p^2) =
      probeMoment g₀ ω α p m k := by
  have ht' (a : Cell) : ω ∘ translatedWord a = ω := funext (ht a)
  unfold packetSum probeMoment
  simp only [ht']
  rw [sum_comm, sum_div, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm, sum_div, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, overlap]
  ring

theorem probeMoment_eq {N : ℕ} {u : Wave (box N g₀)} (hN : 0 < N)
    (h : Large (box N g₀) (2*(m+(2*n+1)))) (hu : Selected N g₀ u)
    (α : ℝ × ℝ) (p : ℝ) :
    responseMoment (box N g₀) u α p m n =
      probeMoment g₀ (localState (box N g₀) u) α p m n := by
  rw [responseMoment_wave hu.ground, waveMoment, packetSum_eq (box_fits g₀ hN) h
    (show Odd (2*n+1) from ⟨n,rfl⟩), packetSum_invariant g₀ (local_shift hu)]

theorem probeMoment_continuous (g₀ : ℝ) (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) :
    Continuous (fun ω => probeMoment g₀ ω α p m k) := by
  unfold probeMoment
  unfold localKernel
  fun_prop

theorem probeMoment_tendsto {T : ℕ → ℕ} {v : ∀ i, Wave (box (T i) g₀)}
    (h : Approaches g₀ T v ω) (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) :
    Tendsto (fun i => responseMoment (box (T i) g₀) (v i) α p m k) atTop
      (𝓝 (probeMoment g₀ ω α p m k)) := by
  apply (((probeMoment_continuous g₀ α p m k).tendsto _).comp h.2.2).congr'
  filter_upwards [h.large (2*(m+(2*k+1))), h.2.1.eventually (eventually_gt_atTop 0)] with i hi hT
  exact (probeMoment_eq hT hi (h.1 i) α p).symm

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Plane.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Pauli.Patch

variable {ω : State} {g₀ : ℝ}

def planeMoment (g₀ : ℝ) (ω : State) (α : ℝ × ℝ) (p : ℝ) (k : ℕ) : ℝ :=
  (∑ b : Bool, ∑ x : Vertex (2*k+1),
    Real.cos (p * displacement α b x.val) * localKernel g₀ ω (2*k+1) b x) / (4*p^2)

def longMoment (g₀ : ℝ) (ω : State) (α : ℝ × ℝ) (k : ℕ) : ℝ :=
  (∑ b : Bool, ∑ x : Vertex (2*k+1),
    (-(displacement α b x.val)^2 / 2) * localKernel g₀ ω (2*k+1) b x) / 4

theorem planeMoment_continuous (g₀ : ℝ) (α : ℝ × ℝ) (p : ℝ) (k : ℕ) :
    Continuous (fun ω => planeMoment g₀ ω α p k) := by
  unfold planeMoment localKernel
  fun_prop

theorem planeMoment_linear (g₀ : ℝ) (ω φ : State) (s t : ℝ) (α : ℝ × ℝ) (p : ℝ) (k : ℕ) :
    planeMoment g₀ (s • ω + t • φ) α p k =
      s * planeMoment g₀ ω α p k + t * planeMoment g₀ φ α p k := by
  simp only [planeMoment, localKernel_linear, mul_add, sum_add_distrib,
    ← mul_div_assoc, mul_sum, mul_left_comm s, mul_left_comm t]
  ring

theorem planeMoment_tendsto (g₀ : ℝ) (ω : State) (α : ℝ × ℝ) (p : ℝ) (k : ℕ) :
    Tendsto (fun m => probeMoment g₀ ω α p m k) atTop (𝓝 (planeMoment g₀ ω α p k)) := by
  unfold probeMoment planeMoment
  apply Tendsto.div_const
  refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun x _ => ?_
  simpa only [one_mul] using (overlap_tendsto x.val.1).mul_const
    (Real.cos (p * displacement α b x.val) * localKernel g₀ ω (2*k+1) b x)

theorem sin_from_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases h : x = 0
  · simp [h]
  · rw [Real.sinc, ite_eq_right h, mul_div_cancel₀ _ h]

theorem sin_slope (x : ℝ) :
    Tendsto (fun p : ℝ => Real.sin (p*x) / p) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun p : ℝ => p*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const x
  have hs : Tendsto (fun p : ℝ => x * Real.sinc (p*x)) (𝓝[>] 0) (𝓝 x) := by
    simpa [Function.comp_def] using ((Real.continuous_sinc.tendsto _).comp ht).const_mul x
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  rw [sin_from_sinc]
  field_simp

theorem cos_slope (x : ℝ) :
    Tendsto (fun p : ℝ => (Real.cos (p*x) - 1) / p^2) (𝓝[>] 0) (𝓝 (-x^2/2)) := by
  have ht := ((sin_slope (x/2)).pow 2).const_mul (-2)
  rw [show -2 * (x/2)^2 = -x^2 / 2 from by ring] at ht
  apply ht.congr'
  filter_upwards with p
  have he : Real.cos (p*x) - 1 = -2 * Real.sin (p*(x/2))^2 := by
    rw [show p*x = 2 * (p*(x/2)) from by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (p*(x/2))]
  rw [he]
  ring

theorem planeMoment_cancel (hω : Bulk g₀ ω) (α : ℝ × ℝ) (p : ℝ) (k : ℕ) :
    planeMoment g₀ ω α p k = (∑ b : Bool, ∑ x : Vertex (2*k+1),
      ((Real.cos (p * displacement α b x.val) - 1) / p^2) *
        localKernel g₀ ω (2*k+1) b x) / 4 := by
  rw [planeMoment, show ∀ x : ℝ, x / (4 * p^2) = (x / p^2) / 4 from fun _ => by ring]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [div_mul_eq_mul_div, sub_mul, one_mul, ← sum_div, sum_sub_distrib,
    localKernel_sum_bulk hω (show Odd (2*k+1) from ⟨k,rfl⟩), sub_zero]

theorem longMoment_tendsto (hω : Bulk g₀ ω) (α : ℝ × ℝ) (k : ℕ) :
    Tendsto (fun p => planeMoment g₀ ω α p k) (𝓝[>] 0) (𝓝 (longMoment g₀ ω α k)) := by
  simp_rw [planeMoment_cancel hω, longMoment]
  apply Tendsto.div_const
  refine tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => ?_
  exact (cos_slope _).mul_const _

end Bilayer.Ward
