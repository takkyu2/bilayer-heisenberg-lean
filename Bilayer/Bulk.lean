module
public import Bilayer.Selection
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Joint limits on all Pauli words. State selection is made before taking subsequences. -/
@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped ComplexConjugate

namespace Bilayer
variable {n : ℕ} {g : ℝ}

def Selected (n : ℕ) (g : ℝ) (u : Wave (box n g)) : Prop :=
  0 ≤ g ∧ Canonical (box n g) u ∧ (g = 0 →
    ∃ v : Wave (plane n), Canonical (plane n) v ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ u = z • tensor v v)

theorem selected_iff (hg : 0 ≤ g) (u : Wave (box n g)) :
    Selected n g u ↔ Ground (box n g) u := by
  refine ⟨fun h => (box_canonical hg u).mp h.2.1,
    fun h => ⟨hg,(box_canonical hg u).mpr h,?_⟩⟩
  rintro rfl
  obtain ⟨v,hv⟩ := exists_ground (plane n)
  exact ⟨v,(plane_canonical v).mpr hv,zero_product hv h⟩

theorem Selected.ground {u : Wave (box n g)} (h : Selected n g u) :
    Ground (box n g) u := (selected_iff h.1 _).mp h

theorem exists_selected (hg : 0 ≤ g) (n : ℕ) : ∃ u, Selected n g u := by
  simp_rw [selected_iff hg]
  exact exists_ground _

def Approaches (g : ℝ) (N : ℕ → ℕ) (ψ : ∀ k, Wave (box (N k) g)) (ω : State) : Prop :=
  (∀ k, Selected (N k) g (ψ k)) ∧ Tendsto N atTop atTop ∧
    Tendsto (fun k => localState (box (N k) g) (ψ k)) atTop (𝓝 ω)

def Bulk (g : ℝ) (ω : State) : Prop :=
  ∃ (N : ℕ → ℕ) (ψ : ∀ k, Wave (box (N k) g)), Approaches g N ψ ω

theorem Approaches.large {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)} {ω : State}
    (h : Approaches g N ψ ω) (m : ℕ) : ∀ᶠ k in atTop, Large (box (N k) g) m := by
  filter_upwards [h.2.1.eventually (eventually_ge_atTop m)] with k hk
  exact box_large g (by unfold side; omega)

/- Compactness adapted from HoneycombLean/Compact.lean (Apache-2.0). -/
theorem bulk_subseq (N : ℕ → ℕ) (ψ : ∀ k, Wave (box (N k) g))
    (h : ∀ k, Selected (N k) g (ψ k)) (hN : Tendsto N atTop atTop) :
    ∃ (ω : State) (u : ℕ → ℕ), StrictMono u ∧
      Approaches g (N ∘ u) (fun k => ψ (u k)) ω := by
  let K := Set.univ.pi (fun _ : Word => Metric.closedBall (0 : ℂ) 1)
  have hc : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm : ∀ k, localState (box (N k) g) (ψ k) ∈ K := by
    intro k w _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact localState_bound (h k).ground.1 w
  obtain ⟨ω, _, u, hu, hω⟩ := hc.tendsto_subseq hm
  exact ⟨ω, u, hu, fun k => h (u k), hN.comp hu.tendsto_atTop, hω⟩

theorem exists_bulk (hg : 0 ≤ g) : ∃ ω, Bulk g ω := by
  choose ψ hψ using exists_selected hg
  obtain ⟨ω, u, _, ha⟩ := bulk_subseq (g := g) id ψ hψ tendsto_id
  exact ⟨ω, id ∘ u, fun n => ψ (u n), ha⟩

theorem Bulk.norm_le {ω : State} (h : Bulk g ω) (w : Word) : ‖ω w‖ ≤ 1 := by
  obtain ⟨N,ψ,h⟩ := h
  exact le_of_tendsto ((tendsto_pi_nhds.mp h.2.2 w).norm)
    (Eventually.of_forall fun k => localState_bound (h.1 k).ground.1 w)

theorem Bulk.normalized {ω : State} (h : Bulk g ω) : ω ([],[]) = 1 := by
  obtain ⟨N,ψ,h⟩ := h
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp h.2.2 ([],[]))
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
  have hm := Translation.pairing_self (ψ k)
  rw [(h.1 k).ground.1, Complex.ofReal_one] at hm
  have hf (σ : Config (box (N k) g)) : Bilayer.flip (box (N k) g) [] σ = σ := by
    funext i; simp [Bilayer.flip]
  simpa [localState,Translation.pairing,hf] using hm.symm

def square (m : ℕ) : Finset Cell :=
  (Finset.Icc (0 : ℤ) m) ×ˢ (Finset.Icc (0 : ℤ) m)

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Window.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer
variable {g : ℝ}

@[simp] theorem flip_nil (P : Period) (σ : Config P) : flip P [] σ = σ := by
  funext i
  simp [flip]

theorem sign_pair (P : Period) (ψ : Wave P) (i j : Cell × Bool) :
    (localState P ψ ([i,j], [])).re =
    ∑ σ, ‖ψ σ‖ ^ 2 * spin (σ (project P i)) * spin (σ (project P j)) := by
  simp only [localState, Complex.re_sum, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, flip_nil]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_right_comm, Complex.conj_mul']
  simp [← Complex.ofReal_pow, mul_assoc]

theorem corr_local (P : Period) (ψ : Wave P) (r s : Cell) :
    corr (localState P ψ) r s =
      (∑ σ, ‖ψ σ‖ ^ 2 * (stagger P σ r * stagger P σ s)) / 16 := by
  unfold corr
  rw [sign_pair, sign_pair, sign_pair, sign_pair, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [project, stagger]
  ring

theorem moment_local (F : Finset Cell) (P : Period) (ψ : Wave P) :
    moment (localState P ψ) F = Q F P ψ := by
  unfold moment Q
  simp_rw [corr_local, ← Finset.sum_div]
  rw [div_div]
  congr 1
  rw [Finset.sum_comm (s := F) (t := F)]
  simp_rw [Finset.sum_comm (s := F) (t := (Finset.univ : Finset (Config P)))]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [← Finset.mul_sum]

theorem continuous_corr (r s : Cell) : Continuous (fun ω => corr ω r s) := by
  unfold corr
  fun_prop

theorem continuous_moment (F : Finset Cell) : Continuous (fun ω => moment ω F) := by
  unfold moment
  exact (continuous_finsetSum _ fun r _ =>
    continuous_finsetSum _ fun s _ => continuous_corr r s).div_const _

theorem Approaches.moment_limit {P : ℕ → ℕ} {ψ : ∀ n, Wave (box (P n) g)} {ω : State}
    (h : Approaches g P ψ ω) (F : Finset Cell) :
    Tendsto (fun n => Q F (box (P n) g) (ψ n)) atTop (𝓝 (moment ω F)) := by
  simpa only [Function.comp_def, moment_local] using
    ((continuous_moment F).tendsto ω).comp h.2.2

theorem moment_nonneg {ω : State} (h : Bulk g ω) (F : Finset Cell) : 0 ≤ moment ω F := by
  obtain ⟨P, ψ, h⟩ := h
  exact ge_of_tendsto (h.moment_limit F) (Eventually.of_forall fun n => by
    unfold Q
    positivity)

theorem bragg_le_moment {ω : State} (h : Bulk g ω) {F : Finset Cell} (hF : F.Nonempty) :
    bragg ω ≤ moment ω F :=
  csInf_le ⟨0, by rintro _ ⟨G, _, rfl⟩; exact moment_nonneg h G⟩ ⟨F, hF, rfl⟩

theorem le_bragg {b : ℝ} {ω : State}
    (h : ∀ F : Finset Cell, F.Nonempty → b ≤ moment ω F) : b ≤ bragg ω := by
  apply le_csInf
  · exact ⟨_, {0}, Finset.singleton_nonempty _, rfl⟩
  · rintro _ ⟨F, hn, rfl⟩
    exact h F hn

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Correlation.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer
variable {g : ℝ}

open Translation

theorem corr_shift {ω : State} (hω : Bulk g ω) (a r s : Cell) :
    corr ω (a + r) (a + s) = corr ω r s := by
  obtain ⟨P, ψ, h⟩ := hω
  have ht (x y : Cell) := ((continuous_corr x y).tendsto ω).comp h.2.2
  apply tendsto_nhds_unique (ht (a+r) (a+s))
  apply (ht r s).congr'
  filter_upwards with n
  simp only [Function.comp_apply, corr_local]
  congr 1
  symm
  refine Fintype.sum_equiv (pre (shift (q (box (P n) g) a))) _ _ fun σ => ?_
  rw [show ψ n (pre (shift (q (box (P n) g) a)) σ) = ψ n σ from box_translate (h.1 n).1 (h.1 n).ground (q (box (P n) g) a) σ]
  simp [stagger]

theorem corr_abs {ω : State} (hω : Bulk g ω) (r s : Cell) : |corr ω r s| ≤ 1 / 4 := by
  obtain ⟨P, ψ, h⟩ := hω
  have ha (w : Word) : |(ω w).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    exact le_of_tendsto ((tendsto_pi_nhds.mp h.2.2 w).norm)
      (Eventually.of_forall fun n => localState_bound (h.1 n).ground.1 w)
  have h' (i j : Bool) := abs_le.mp (ha ([(r,i), (s,j)], []))
  unfold corr
  rw [abs_le]
  constructor <;> linarith [h' false false, h' false true, h' true false, h' true true]

def moved (a : Cell) (F : Finset Cell) : Finset Cell :=
  F.map (Equiv.addLeft a).toEmbedding

theorem moment_shift {ω : State} (hω : Bulk g ω) (a : Cell) (F : Finset Cell) :
    moment ω (moved a F) = moment ω F := by
  simp [moment, moved, Finset.sum_map, corr_shift hω]

def mixed (ω : State) (E F : Finset Cell) : ℝ :=
  E.expect fun r => F.expect fun s => corr ω r s

theorem mixed_sum (ω : State) (E F : Finset Cell) :
    mixed ω E F = (∑ r ∈ E, ∑ s ∈ F, corr ω r s) / (E.card * (F.card : ℝ)) := by
  simp only [mixed, Finset.expect_eq_sum_div_card, ← Finset.sum_div, div_div, mul_comm]

theorem mixed_self (ω : State) (F : Finset Cell) :
    mixed ω F F = moment ω F := by rw [mixed_sum, moment, sq]

theorem mixed_local (P : Period) (ψ : Wave P) (E F : Finset Cell) :
    mixed (localState P ψ) E F =
      ∑ σ, ‖ψ σ‖ ^ 2 * ((∑ r ∈ E, stagger P σ r) / (4 * E.card)) *
                         ((∑ s ∈ F, stagger P σ s) / (4 * F.card)) := by
  rw [mixed_sum]
  simp_rw [corr_local, ← Finset.sum_div, div_div]
  simp_rw [Finset.sum_comm (s := F) (t := (Finset.univ : Finset (Config P)))]
  simp_rw [Finset.sum_comm (s := E) (t := (Finset.univ : Finset (Config P)))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem continuous_mixed (E F : Finset Cell) : Continuous (fun ω => mixed ω E F) := by
  simp_rw [mixed_sum]
  exact (continuous_finsetSum _ fun r _ =>
    continuous_finsetSum _ fun s _ => continuous_corr r s).div_const _

theorem mixed_le {ω : State} (hω : Bulk g ω) (E F : Finset Cell) :
    2 * mixed ω E F ≤ moment ω E + moment ω F := by
  obtain ⟨P, ψ, h⟩ := hω
  rw [← mixed_self, ← mixed_self]
  have ht (U V : Finset Cell) := ((continuous_mixed U V).tendsto ω).comp h.2.2
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht E F)) ((ht E E).add (ht F F))
  filter_upwards with n
  simp only [Function.comp_apply, mixed_local, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  generalize (∑ r ∈ E, stagger (box (P n) g) σ r) / (4 * E.card) = x
  generalize (∑ r ∈ F, stagger (box (P n) g) σ r) / (4 * F.card) = y
  nlinarith [mul_nonneg (sq_nonneg ‖ψ n σ‖) (sq_nonneg (x - y))]

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Folner.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer
variable {g : ℝ}

open Finset

theorem boundary_mean (D : Finset Cell) (r : Cell) (f : Cell → ℝ)
    (hf : ∀ s, |f s| ≤ 1 / 4) :
    D.expect f ≤ (moved r D).expect f +
      (((moved r D \ D).card : ℝ) / D.card) := by
  let E := moved r D
  have he : E.card = D.card := card_map _
  have hs (S : Finset Cell) : |∑ s ∈ S, f s| ≤ (S.card : ℝ) * (1/4) := by
    apply (abs_sum_le_sum_abs f S).trans
    simpa using sum_le_sum (s := S) (fun i _ => hf i)
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, he, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h₁ := (abs_le.mp (hs (D \ E))).2
  have h₂ := (abs_le.mp (hs (E \ D))).1
  rw [card_sdiff_comm he.symm] at h₁
  have h₃ := sum_inter_add_sum_sdiff D E f
  have h₄ := sum_inter_add_sum_sdiff E D f
  rw [inter_comm E D] at h₄
  change ∑ s ∈ D, f s ≤ ∑ s ∈ E, f s + ((E \ D).card : ℝ)
  linarith [Nat.cast_nonneg (α := ℝ) (E \ D).card]

theorem mixed_col (ω : State) (D E : Finset Cell) :
    mixed ω D E = E.expect fun s => D.expect fun t => corr ω t s :=
  expect_comm D E (corr ω)

theorem mixed_moved (ω : State) (D E : Finset Cell) (a : Cell) :
    mixed ω D (moved a E) =
    E.expect fun s => D.expect fun t => corr ω t (a + s) := by
  rw [mixed_col]
  simp only [moved, expect_eq_sum_div_card, sum_map, card_map, Equiv.coe_toEmbedding,
    Equiv.coe_addLeft]

/-- Uniform small boundary over the fixed window implies a comparison of moments. -/
theorem moment_boundary {ω : State} (hω : Bulk g ω) {D F : Finset Cell} (hd : D.Nonempty)
    (hf : F.Nonempty) (ε : ℝ)
    (hε : ∀ r ∈ F, ((moved r D \ D).card : ℝ) / D.card ≤ ε) :
    moment ω D ≤ moment ω F + 2 * ε := by
  have hb : moment ω D - ε ≤ F.expect (fun r => mixed ω D (moved r D)) := by
    apply le_expect hf
    intro r hr
    rw [← mixed_self, mixed_col, mixed_col, sub_le_iff_le_add]
    apply le_trans _ (add_le_add_right (hε r hr) _)
    apply boundary_mean
    intro s
    exact (abs_expect_le _ _).trans (expect_le hd fun t _ => corr_abs hω t s)
  have he : F.expect (fun r => mixed ω D (moved r D)) =
      D.expect (fun u => mixed ω D (moved u F)) := by
    simp_rw [mixed_moved]
    rw [expect_comm F D]
    apply expect_congr rfl
    intro u _
    simp_rw [add_comm _ u]
  rw [he] at hb
  have hu : 2 * D.expect (fun u => mixed ω D (moved u F)) ≤ moment ω D + moment ω F := by
    rw [mul_expect]
    apply expect_le hd
    intro u _
    simpa only [moment_shift hω] using mixed_le hω D (moved u F)
  linarith

theorem bragg_tendsto {ω : State} (hω : Bulk g ω) {D : ℕ → Finset Cell} (hd : Folner D) :
    Tendsto (fun n => moment ω (D n)) atTop (𝓝 (bragg ω)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (bragg_le_moment hω (hd.1 n))
  intro a ha
  obtain ⟨_, ⟨F, hf, rfl⟩, hF⟩ := exists_lt_of_csInf_lt
    (s := {x | ∃ F : Finset Cell, F.Nonempty ∧ x = moment ω F})
    ⟨_, {0}, singleton_nonempty _, rfl⟩ ha
  let ε := (a - moment ω F) / 4
  have hε : 0 < ε := by unfold ε; linarith
  have hev : ∀ᶠ n in atTop, ∀ r ∈ F,
      ((moved r (D n) \ D n).card : ℝ) / (D n).card ≤ ε :=
    (eventually_all_finset F).mpr fun r _ =>
      (hd.2 r).eventually (ge_mem_nhds hε)
  filter_upwards [hev] with n hn
  refine (moment_boundary hω (hd.1 n) hf ε hn).trans_lt ?_
  unfold ε
  linarith

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Squares.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer
variable {g : ℝ}

open Finset

theorem square_card (m : ℕ) : (square m).card = (m + 1) ^ 2 := by
  simp [square, Int.card_Icc, sq]

theorem square_nonempty (m : ℕ) : (square m).Nonempty :=
  ⟨0, by simp [square]⟩

theorem square_edge (m R : ℕ) (hm : 2 * R ≤ m) (r : Cell)
    (hr : |r.1| ≤ (R : ℤ)) (hs : |r.2| ≤ (R : ℤ)) :
    (moved r (square m) \ square m).card ≤ 4 * R * (m + 1) := by
  let I := Icc (R : ℤ) (m - (R : ℤ))
  have hin : I ×ˢ I ⊆ moved r (square m) ∩ square m := by
    rintro ⟨x, y⟩ h
    simp only [I, mem_product, mem_Icc] at h
    refine mem_inter.mpr ⟨mem_map.mpr ⟨(x,y) - r, ?_, ?_⟩, ?_⟩
    · simp only [square, mem_product, mem_Icc, Prod.fst_sub, Prod.snd_sub]
      have hx := abs_le.mp hr
      have hy := abs_le.mp hs
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · change r + ((x,y) - r) = (x,y)
      abel
    · simp only [square, mem_product, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have h₁ := card_le_card hin
  have h₂ := card_sdiff_add_card_inter (moved r (square m)) (square m)
  have hI : I.card + 2 * R = m + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  rw [card_product] at h₁
  rw [show (moved r (square m)).card = (m + 1) ^ 2 by
    rw [moved, card_map, square_card]] at h₂
  nlinarith [congrArg (fun n : ℕ => n * n) hI, congrArg (fun n : ℕ => 4 * R * n) hI]

theorem square_folner : Folner square := by
  refine ⟨square_nonempty, fun r => ?_⟩
  let R := max r.1.natAbs r.2.natAbs
  have hr : |r.1| ≤ (R : ℤ) := by
    simp [R]
  have hs : |r.2| ≤ (R : ℤ) := by
    simp [R]
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (tendsto_const_nhds (x := (4 : ℝ) * R) |>.div_atTop ht)
  filter_upwards [eventually_ge_atTop (2 * R)] with m hm
  rw [square_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : ((moved r (square m) \ square m).card : ℝ) ≤ 4 * R * ((m : ℝ) + 1) := by
    exact_mod_cast square_edge m R hm r hr hs
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem square_bragg {ω : State} (h : Bulk g ω) :
    Tendsto (fun n => moment ω (square n)) atTop (𝓝 (bragg ω)) :=
  bragg_tendsto h square_folner

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Translation/Local.lean (Apache-2.0). -/


open Classical Finset
open scoped ComplexConjugate

namespace Bilayer.Translation
variable {g : ℝ}

variable {P : Period} {L : ℝ} {u v : Wave P}

open Filter Topology

def translatedSite (a : Cell) (i : Cell × Bool) : Cell × Bool := (a + i.1, i.2)

def translatedWord (a : Cell) (w : Word) : Word :=
  (w.1.map (translatedSite a), w.2.map (translatedSite a))

theorem project_shift (P : Period) (a : Cell) :
    project P ∘ translatedSite a = shift (q P a) ∘ project P := by
  funext i
  simp [project, translatedSite]

theorem flip_shift (P : Period) (a : Cell) (l : List (Cell × Bool)) (σ : Config P) :
    flip P l (σ ∘ shift (q P a)) = flip P (l.map (translatedSite a)) σ ∘ shift (q P a) := by
  funext i
  simp only [flip, Function.comp_apply, List.map_map, project_shift]
  rw [← List.map_map, List.count_map_of_injective _ _ (shift (q P a)).injective]

theorem flip_nil (σ : Config P) : flip P [] σ = σ := by
  funext i
  simp [flip]

theorem flip_cons (σ : Config P) (x : Cell × Bool) (l : List (Cell × Bool)) :
    flip P (x :: l) σ = toggle (project P x) (flip P l σ) := by
  funext i
  by_cases hi : i = project P x
  · subst i
    simp only [flip, toggle, List.map_cons, List.count_cons, beq_self_eq_true, ite_true,
      Nat.odd_add_one, decide_not]
    generalize decide (Odd ((l.map (project P)).count (project P x))) = b
    cases σ (project P x) <;> cases b <;> rfl
  · simp [flip, toggle, hi, List.count_cons_of_ne (Ne.symm hi)]

theorem flip_single (σ : Config P) (x : Cell × Bool) :
    flip P [x] σ = toggle (project P x) σ := by rw [flip_cons, flip_nil]

theorem flip_two (σ : Config P) (x y : Cell × Bool) :
    flip P [x, y] σ = toggle (project P y) (toggle (project P x) σ) := by
  rw [flip_cons, flip_single, toggle_commute]

/-- Ordered products of diagonal signs and bit flips. -/
def wordAction (P : Period) (w : Word) (u : Wave P) : Wave P :=
  fun σ => (↑((w.1.map (fun i => spin (σ (project P i)))).prod : ℝ) : ℂ) * u (flip P w.2 σ)

theorem wordAction_pairing (u : Wave P) (w : Word) :
    localState P u w = pairing u (wordAction P w u) := by
  simp only [localState, pairing, wordAction, mul_assoc]

theorem wordAction_scale (u : Wave P) (w : Word) (c : ℂ) :
    wordAction P w (c • u) = c • wordAction P w u := by
  funext σ
  simp only [wordAction, Pi.smul_apply, smul_eq_mul]
  ring

theorem local_shift {n : ℕ} {u : Wave (box n g)} (h : Selected n g u) (a : Cell) (w : Word) :
    localState (box n g) u (translatedWord a w) = localState (box n g) u w := by
  refine Fintype.sum_equiv (pre (shift (q (box n g) a))) _ _ fun σ => ?_
  have hσ (τ : Config (box n g)) : u (τ ∘ shift (q (box n g) a)) = u τ := box_translate h.1 h.ground (q (box n g) a) τ
  have hs : (fun i => spin (σ (project (box n g) i))) ∘ translatedSite a =
      (fun i => spin ((σ ∘ shift (q (box n g) a)) (project (box n g) i))) := by
    funext i
    simp [translatedSite, project]
  simp only [translatedWord, List.map_map, hs, pre_apply, hσ, flip_shift]

theorem bulk_shift {ω : State} (h : Bulk g ω) (a : Cell) (w : Word) :
    ω (translatedWord a w) = ω w := by
  obtain ⟨P, ψ, hP⟩ := h
  have ht (v : Word) := tendsto_pi_nhds.mp hP.2.2 v
  apply tendsto_nhds_unique (ht (translatedWord a w))
  exact (ht w).congr' (Eventually.of_forall fun n => (local_shift (hP.1 n) a w).symm)

end Bilayer.Translation
