module

public import Bilayer.Remote

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # Slowly varying staggered averages away from a finite probe -/

def meanX (F : Finset Cell) (P : Period) (σ : Config P) : ℝ :=
  (∑ x ∈ F, stagger P σ x) / (4 * F.card)

def atSite (u : Wave P) (f : Config P → ℝ) (i : Site P) : ℝ :=
  ∑ σ : Config P, ‖u σ‖^2 * f σ * spin (σ i)

def mark (u : Wave P) (f : Config P → ℝ) (r : Cells P) : ℝ :=
  (atSite u f (r,false) - atSite u f (r,true)) / 4

def Away (P : Period) (f : Config P → ℝ) (D : Finset (Cells P)) : Prop :=
  ∀ i : Site P, i.1 ∈ D → ∀ σ : Config P, f (toggle i σ) = f σ

theorem mark_mean (u : Wave P) (F : Finset Cell) (x : Cell) :
    mark u (meanX F P) (q P x) = mixed (localState P u) F {x} := by
  rw [mixed_local, mark, atSite, atSite, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  simp only [sum_singleton,card_singleton,Nat.cast_one,stagger,meanX]
  ring

theorem meanX_abs {F : Finset Cell} (hf : F.Nonempty) (σ : Config P) :
    |meanX F P σ| ≤ 1/2 := by
  have h : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  have hb : |∑ x ∈ F, stagger P σ x| ≤ ∑ _ ∈ F, (2:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    unfold stagger
    cases σ (q P x,false) <;> cases σ (q P x,true) <;> norm_num [spin]
  rw [sum_const,nsmul_eq_mul] at hb
  rw [meanX,abs_div,abs_of_pos (by positivity : 0 < 4*(F.card:ℝ)),
    div_le_iff₀ (by positivity)]
  linarith only [hb]

theorem meanX_mass {F : Finset Cell} (hf : F.Nonempty) {u : Wave P} (hu : mass u = 1) :
    mass (diagonalSpin (meanX F P) u) ≤ 1/4 := by
  rw [diagonal_mass]
  calc
    _ ≤ ∑ σ, ‖u σ‖^2 * (1/2:ℝ)^2 := by
      refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact sq_le_sq.mpr ((meanX_abs hf σ).trans (le_abs_self _))
    _ = _ := by rw [← sum_mul,← mass,hu]; norm_num

theorem meanX_energy {F : Finset Cell} (hf : F.Nonempty)
    (hi : Set.InjOn (q (box n g)) F) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (hg : 0 ≤ g) :
    E u (diagonalSpin (meanX F (box n g)) u) ≤ (g+4)/(4 * F.card) := by
  have h : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  have h₁ := (mode_energy hu (windowCoeff F (box n g))).trans (dirichlet_le _)
  rw [windowCoeff_sq hi] at h₁
  have he : diagonalSpin (meanX F (box n g)) u =
      (((4*(F.card:ℝ))⁻¹:ℝ):ℂ) • diagonalSpin (mode (windowCoeff F (box n g))) u := by
    funext σ
    simp [diagonalSpin,meanX,windowCoeff_mode hi]
    ring
  rw [he,E_real]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
  field_simp
  linarith only [degree_bound n hg]

theorem meanX_away (P : Period) {F S : Finset Cell} (hd : Disjoint F S)
    (hi : Set.InjOn (q P) (↑(F ∪ S) : Set Cell)) :
    Away P (meanX F P) (S.image (q P)) := by
  intro i hi' σ
  obtain ⟨x,hx,he⟩ := mem_image.mp hi'
  unfold meanX
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have hn (b : Bool) : (q P y,b) ≠ i := by
    intro h
    have h' : q P y = q P x := (congrArg Prod.fst h).trans he.symm
    have hxy := hi (mem_union_left S hy) (mem_union_right F hx) h'
    exact disjoint_left.mp hd hy (hxy.symm ▸ hx)
  simp [stagger,toggle_other _ (hn _)]

variable {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)} {ω : State}

theorem eventually_inj (h : Approaches g N ψ ω) (T : Finset Cell) :
    ∀ᶠ k in atTop, Set.InjOn (q (box (N k) g)) T := by
  have he : ∀ᶠ k in atTop, ∀ x ∈ T, ∀ y ∈ T,
      q (box (N k) g) x = q (box (N k) g) y → x = y := by
    refine (eventually_all_finset T).mpr fun x _ => (eventually_all_finset T).mpr fun y _ => ?_
    filter_upwards [h.large ((x-y).1.natAbs + (x-y).2.natAbs)] with k hk hh
    apply sub_eq_zero.mp
    apply hk
    · simpa only [Int.natCast_natAbs] using
        (Int.ofNat_le.mpr (Nat.le_add_right (x-y).1.natAbs (x-y).2.natAbs))
    · simpa only [Int.natCast_natAbs] using
        (Int.ofNat_le.mpr (Nat.le_add_left (x-y).2.natAbs (x-y).1.natAbs))
    · rw [map_sub,hh,sub_self]
  filter_upwards [he] with k hk x hx y hy
  exact hk x hx y hy


theorem auxiliary (h : Approaches g N ψ ω) (S : Finset Cell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ f : Config (box (N k) g) → ℝ,
      Away (box (N k) g) f (S.image (q (box (N k) g))) ∧
      mass (diagonalSpin f (ψ k)) ≤ 1/4 ∧
      E (ψ k) (diagonalSpin f (ψ k)) ≤ ε ∧
      ∀ x ∈ S, bragg ω - ε ≤ mark (ψ k) f (q (box (N k) g) x) := by
  have hω : Bulk g ω := ⟨N,ψ,h⟩
  obtain ⟨K,hK⟩ := exists_nat_gt ((g+4)/(4*ε))
  obtain ⟨F,hd,hc,hF⟩ := remote hω S K (half_pos hε)
  have hf := card_pos.mp (show 0 < F.card by omega)
  have hR : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
  have he : (g+4)/(4 * F.card) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have ht := (div_lt_iff₀ (by positivity : 0<4*ε)).mp
      (hK.trans (show (K:ℝ) < F.card by exact_mod_cast hc))
    linarith only [ht]
  have hl : ∀ᶠ k in atTop, ∀ x ∈ S, bragg ω - ε ≤
      mixed (localState (box (N k) g) (ψ k)) F {x} := by
    refine (eventually_all_finset S).mpr fun x hx => ?_
    have hx' : bragg ω - ε < mixed ω F {x} := by
      simp only [mixed,expect_singleton]
      linarith only [hF x hx,hε]
    exact (((continuous_mixed F {x}).tendsto ω).comp h.2.2).eventually (le_mem_nhds hx')
  filter_upwards [eventually_inj h F,eventually_inj h (F ∪ S),hl] with k hi hi' hk
  have hu := (h.1 k).ground
  refine ⟨meanX F _,meanX_away _ hd hi',meanX_mass hf hu.1,
    (meanX_energy hf hi hu (h.1 k).1).trans he,fun x hx => ?_⟩
  rw [mark_mean]
  exact hk x hx

end Bilayer.Response
