module

public import Bilayer.Phases
public import Bilayer.Order.Certified
public import Bilayer.Quintic.Complete
public import Bilayer.Wide.Complete
public import Bilayer.Station.Complete
public import Bilayer.Angular.Complete
public import Bilayer.Field.Complete
public import Bilayer.Twelve.Complete
public import Bilayer.Paired.Full
public import Bilayer.LevelFive.Full
public import Bilayer.Contour.Full
public import Bilayer.Triad.Lower
public import Bilayer.Layer.Reduced
public import Bilayer.Six.Axial
public import Bilayer.Six.Portions
public import Bilayer.Below.Frozen
public import Bilayer.Triad.Wings
public import Bilayer.Triad.Thick
public import Bilayer.Triad.Ridge
public import Bilayer.Triad.Inner
public import Bilayer.Six.Tilted
public import Bilayer.Six.Joint
public import Bilayer.Six.Bound
public import Bilayer.Pole.Surface
public import Bilayer.Pole.Board
public import Bilayer.Contour.Verify.Corner
public import Bilayer.Paired.Verify.Corner
public import Bilayer.Exchange.Avg
public import Bilayer.Ladder.Data.RidgeLower
public import Bilayer.Paired.Four.Final
public import Bilayer.Sweep.Refined
public import Bilayer.Block.Eight
public import Bilayer.Block.Maps
public import Bilayer.Gram.FastProof
public import Bilayer.OpticalLower
public import Bilayer.Tight.Bound
public import Bilayer.Compact.Four
public import Bilayer.Weighted.Five
public import Bilayer.Spin.Five
public import Bilayer.Corner.Five
public import Bilayer.Paths.Five
public import Bilayer.Slices.Six
public import Bilayer.Counted.Six
public import Bilayer.Overlap.Six
public import Bilayer.Adjacent.Six
public import Bilayer.Marker.Slope
public import Bilayer.Stamp.Cover
public import Bilayer.Stamp.Six
public import Bilayer.Seventh.Full
public import Bilayer.Isolated.Zero
public import Bilayer.Reduction.Intervals
public import Bilayer.Taper.Head
public import Bilayer.Taper.Narrow
public import Bilayer.Below.Full
public import Bilayer.VerifiedRange
public import Bilayer.Iris.Close

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Solution
open Translation Ward

/-! # Results on the physical bilayer

The statements in Target are fixed separately in Spec. In particular the
uniform bound below has its own constants and does not stand for Target.Strong.
-/

variable {g J : ℝ} {n : ℕ} {ω : State}

theorem existence : Target.Existence := target_existence

theorem finite (hg : 0 ≤ g) (hJ : 0 < J) (n : ℕ) :
    (∃ u, Ground (box n g) u) ∧
    (∀ u, Ground (box n g) u → Selected n g u ∧ Singlet u ∧
      ∀ v, Ground (box n g) v → ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧
    E₀ J g n < E₁ J g n :=
  ⟨exists_ground _, fun u hu =>
    ⟨(selected_iff hg u).mpr hu, box_singlet hg hu, fun _ => box_unique hg hu⟩,
    levels_strict hg hJ n⟩

theorem optics (hω : Bulk g ω) (α : ℝ × ℝ) :
    ∃! D, Optical g ω α D ∧ 0 ≤ D := by
  obtain ⟨D,hD,ho⟩ := optical_exists hω α
  exact ⟨D,⟨ho,hD⟩,fun _ h => Optical.unique hω h.1 ho⟩

theorem side_two (hg : 47/10 ≤ g) (hJ : 0 < J) :
    J*(g-939/200) ≤ E₁ J g 0 - E₀ J g 0 := Triplet.side_two_target hg hJ

theorem side_four (hg : 49752/10000 ≤ g) (hJ : 0 < J) :
    J*(g-939/200) ≤ E₁ J g 1 - E₀ J g 1 := by
  obtain ⟨u,hu⟩ := exists_ground (box 1 g)
  obtain ⟨v,hv,ho,he,_⟩ := E₁_attained (by linarith : 0 ≤ g) J hu
  rw [he,level_diff hJ hu v hv]
  have h := Triplet.Cluster.Stamp.InnerFour.four hg hu v ho
  rw [hv,mul_one] at h
  exact mul_le_mul_of_nonneg_left h hJ.le

theorem strong (hg : 493/96 ≤ g) :
    UniformGap g (g-101/20) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J*(g-101/20) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ α : ℝ × ℝ, Optical g ω α 0 := by
  have h := Triplet.gap_stamp hg
  have hd : 0 < g-101/20 := by linarith
  exact ⟨h,fun _ hJ => h.levels (by linarith) hJ,
    fun _ hω => ⟨h.bragg_zero hd hω, h.optical_zero hd hω⟩⟩

theorem strong_sharp (hg : 49752/10000 ≤ g) :
    UniformGap g (g-939/200) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J*(g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ α : ℝ × ℝ, Optical g ω α 0 := by
  have h := Triplet.gap_below hg
  have hd : 0 < g-939/200 := by linarith
  exact ⟨h,fun _ hJ => h.levels (by linarith) hJ,
    fun _ hω => ⟨h.bragg_zero hd hω, h.optical_zero hd hω⟩⟩

theorem energy (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      (66877850 + g*5754500)/100000000 < Order.binding u := Field.lower hg

theorem ridge_energy (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      52347142/10^8 + g*(23074212/10^8) < Order.binding u :=
  SquareBand.Input.Ridge.line hg

theorem ladder_energy (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      max (53658568/10^8 + g*(22341400/10^8)) (53328536/10^8 + g*(22529489/10^8)) <
        Order.binding u := by
  filter_upwards [SquareBand.Input.Rails.line hg, SquareBand.Input.Spur.line hg] with n h₁ h₂
  exact fun u hu => max_lt (h₁ u hu) (h₂ u hu)

theorem strong_phase (hg : 49752/10000 ≤ g) :
    (∀ n, ∀ u v, Ground (box n g) u → Ground (box n g) v →
      ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧ UniformGap g (g-939/200) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J * (g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ a, Optical g ω (axis a) 0 := by
  obtain ⟨h,he,hb⟩ := strong_sharp hg
  exact ⟨fun _ _ _ hu hv => box_unique (by linarith) hu hv,h,he,fun _ hω =>
    ⟨(hb _ hω).1,fun a => (hb _ hω).2 (axis a)⟩⟩

theorem uniform_margin (hg : 5 ≤ g) (hJ : 0 < J) (n : ℕ) :
    J*(61/200) ≤ E₁ J g n - E₀ J g n :=
  (mul_le_mul_of_nonneg_left (by linarith : (61:ℝ)/200 ≤ g-939/200) hJ.le).trans
    ((strong_sharp (g:=g) (by linarith)).2.1 J hJ n)

theorem uniform_margin_below (hg : 49752/10000 ≤ g) (hJ : 0 < J) (n : ℕ) :
    J*(1401/5000) ≤ E₁ J g n - E₀ J g n :=
  (mul_le_mul_of_nonneg_left (by linarith : (1401:ℝ)/5000 ≤ g-939/200) hJ.le).trans
    ((strong_sharp hg).2.1 J hJ n)

theorem no_order (hg : 49752/10000 ≤ g) : g ∉ ordered :=
  fun ho => ordered_gapless ho (by linarith : 0 < g-939/200) (Triplet.gap_below hg)

theorem boundary_from_order (h : g ∈ ordered) :
    ∃ a ∈ Set.Icc g (49752/10000 : ℝ), a ∈ frontier ordered :=
  exists_boundary_of_mem (le_of_not_ge fun hh => no_order hh h) h (no_order le_rfl)


/-- Both axes at arbitrary coupling and for every bulk accumulation point. -/
theorem optical_lower (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D := by
  obtain ⟨D,hD⟩ := Response.all_axes hω a
  exact ⟨D,hD,fun _ h => Optical.unique hω h.1 hD.1⟩

theorem drude : Target.Drude := Response.drude

theorem order (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := Triad.narrow_outer hl hr hω

theorem order_middle (hl : 24266/1000000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := Triad.narrow_middle hl hr hω

theorem order_inner (hl : 3/10 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Signal.inner_band hl hr hω

theorem order_extended (hl : 27735/1000000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Triad.narrow_inner hl hr hω

theorem order_quarter (hl : 1/4 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Signal.quarter hl hr hω

theorem inner_transport (hl : 27735/1000000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 1/250000 ≤ D := by
  obtain ⟨D,⟨ho,h⟩,_⟩ := optical_lower hω a
  refine ⟨D,⟨ho,?_⟩,fun _ h' => Optical.unique hω h'.1 ho⟩
  have hb := order_extended hl hr hω
  nlinarith [sq_nonneg (bragg ω - 1/1000)]

theorem middle_transport (hl : 24266/1000000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 1/1562500 ≤ D := by
  obtain ⟨D,⟨ho,h⟩,_⟩ := optical_lower hω a
  refine ⟨D,⟨ho,?_⟩,fun _ h' => Optical.unique hω h'.1 ho⟩
  have hb := order_middle hl hr hω
  nlinarith [sq_nonneg (bragg ω - 1/2500)]

theorem ordered_transport (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000)
    (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 1/100000000 ≤ D := by
  obtain ⟨D,⟨ho,h⟩,_⟩ := optical_lower hω a
  refine ⟨D,⟨ho,?_⟩,fun _ h' => Optical.unique hω h'.1 ho⟩
  have hb := order hl hr hω
  nlinarith [sq_nonneg (bragg ω - 1/20000)]

theorem gapless_of_mem (ho : g ∈ ordered) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro N hN
  choose ψ hψ using fun k => exists_selected ho.1 (N k)
  obtain ⟨ω,m,_,hm⟩ := bulk_subseq N ψ hψ hN
  exact ⟨m, hm.gapless (ho.2 ω ⟨_,_,hm⟩) hJ⟩

theorem gapless (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) :=
  gapless_of_mem (Triad.narrow_ordered hl hr) hJ

/-! ## Limit at zero coupling and estimates for arbitrary windows -/

theorem order_zero {ω : State} (hω : Bulk 0 ω) : 27/20000 ≤ bragg ω :=
  Isolated.zero_minimum hω

theorem order_positive_line (hg : 0 < g) (hω : Bulk g ω) :
    0.002723 - 27.813*g ≤ bragg ω :=
  XY.Square.Layers.Sheet.positive_line hg hω

theorem order_small (hg : 0 ≤ g) (ht : g ≤ 0.000096) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω :=
  XY.Square.Layers.Sheet.weak_outer hg ht hω

theorem order_small_middle (hg : 0 ≤ g) (ht : g ≤ 0.0000835) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω :=
  XY.Square.Layers.Sheet.weak_middle hg ht hω

theorem order_small_inner (hg : 0 ≤ g) (ht : g ≤ 0.0000619) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω :=
  XY.Square.Layers.Sheet.weak_inner hg ht hω

theorem gapless_small (hg : 0 ≤ g) (ht : g ≤ 0.0000979) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) :=
  gapless_of_mem (XY.Square.Layers.Sheet.weak_ordered hg ht) hJ

theorem weak_explicit (hg : 0 ≤ g) (ht : g ≤ 0.0000493) (hω : Bulk g ω) :
    27/20000 ≤ bragg ω ∧
    ∀ a : Bool, ∃! D, Optical g ω (axis a) D ∧ 729/100000000 ≤ D := by
  have h := XY.Square.Layers.Sheet.weak_closed hg ht hω
  refine ⟨h,fun a => ?_⟩
  obtain ⟨D,⟨he,hb⟩,_⟩ := optical_lower hω a
  refine ⟨D,⟨he,?_⟩,fun _ h' => Optical.unique hω h'.1 he⟩
  nlinarith [sq_nonneg (bragg ω - 27/20000)]

theorem order_weak :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ → ∀ ξ, Bulk g ξ →
      27/20000 ≤ bragg ξ :=
  Isolated.closed_minimum

theorem order_positive_near {b : ℝ} (hb : b < 27/10000) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ → b ≤ bragg ξ :=
  Isolated.positive_minimum hb

theorem same_zero {ω ξ : State} (hω : Bulk 0 ω) (hξ : Bulk 0 ξ) : bragg ω = bragg ξ :=
  Weak.same_zero hω hξ

theorem right_limit {ω : State} (hω : Bulk 0 ω) {ξ : ℝ → State}
    (hs : ∀ g : ℝ, 0 < g → Bulk g (ξ g)) :
    Tendsto (fun g => bragg (ξ g)) (𝓝[>] 0) (𝓝 (2*bragg ω)) :=
  Weak.right_limit hω hs

theorem strict_jump {ω : State} (hω : Bulk 0 ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ →
      bragg ω + 27/40000 ≤ bragg ξ :=
  Isolated.strict_jump hω

theorem peak_limit {g : ℝ} {ω : State} {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
    (h : Approaches g N ψ ω) :
    Tendsto (fun k => Order.peak (ψ k)) atTop (𝓝 (bragg ω)) :=
  Resolution.peak_limit h

theorem window_rate {g : ℝ} {ω : State} {F : Finset Cell} {M : ℕ}
    (hω : Bulk g ω) (hM : 0 < M) (hA : M^2 ≤ F.card) :
    moment ω F ≤ bragg ω + 5*(1+g)/M :=
  Resolution.window_rate hω hM hA

theorem all_windows {g : ℝ} {ω : State} (hω : Bulk g ω) {D : ℕ → Finset Cell}
    (hd : Tendsto (fun k => (D k).card) atTop atTop) :
    Tendsto (fun k => moment ω (D k)) atTop (𝓝 (bragg ω)) :=
  Resolution.all_windows hω hd

theorem symmetric_vanishes {g : ℝ} (hg : 0 < g) {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
    (h : ∀ k, Ground (box (N k) g) (ψ k)) (hN : Tendsto N atTop atTop)
    {D : ℕ → Finset Cell} (hd : Tendsto (fun k => (D k).card) atTop atTop)
    (hi : ∀ᶠ k in atTop, Set.InjOn (wrap (N k)) (D k)) :
    Tendsto (fun k => Resolution.symmetric (D k) (ψ k)) atTop (𝓝 0) :=
  Resolution.symmetric_vanishes hg h hN hd hi

theorem weak_phase :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ →
      g ∈ ordered ∧ (∀ J : ℝ, 0 < J → Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0)) ∧
      ∀ ξ, Bulk g ξ → ∀ a : Bool, ∃! D, Optical g ξ (axis a) D ∧ 729/100000000 ≤ D := by
  obtain ⟨δ,hδ,h⟩ := order_weak
  refine ⟨δ,hδ,fun g hg hd => ?_⟩
  have h₁ := h g hg hd
  have ho : g ∈ ordered := ⟨hg,fun ξ hξ => lt_of_lt_of_le (by norm_num) (h₁ ξ hξ)⟩
  refine ⟨ho,fun _ hJ => gapless_of_mem ho hJ,fun ξ hξ a => ?_⟩
  obtain ⟨D,⟨he,hb⟩,_⟩ := optical_lower hξ a
  refine ⟨D,⟨he,?_⟩,fun _ h' => Optical.unique hξ h'.1 he⟩
  nlinarith [h₁ ξ hξ,sq_nonneg (bragg ξ - 27/20000)]

theorem boundary : ∃ a ∈ Set.Icc (18524/10000 : ℝ) (49752/10000), a ∈ frontier ordered :=
  boundary_from_order (Triad.narrow_ordered (by norm_num) le_rfl)

/-! ## Connected interval of ordered couplings -/

/-- Every selected accumulation state, including the specified product at zero.
Both estimates apply in the overlap [0.021948,0.022]. -/
theorem order_interval (hg : 0 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g 0.022 with ht|ht
  · exact XY.Square.Layers.Both.interval hg ht hω
  exact order (by linarith) hr hω

theorem ordered_interval (hg : 0 ≤ g) (hr : g ≤ 18524/10000) : g ∈ ordered :=
  ⟨hg,fun _ hω => lt_of_lt_of_le (by norm_num) (order_interval hg hr hω)⟩

theorem transport_interval (hg : 0 ≤ g) (hr : g ≤ 18524/10000)
    (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D ∧ 1/100000000 ≤ D := by
  obtain ⟨D,⟨ho,h⟩,_⟩ := optical_lower hω a
  refine ⟨D,⟨ho,h,?_⟩,fun _ h' => Optical.unique hω h'.1 ho⟩
  have hb := order_interval hg hr hω
  nlinarith [sq_nonneg (bragg ω - 1/20000)]

theorem gapless_interval (hg : 0 ≤ g) (hr : g ≤ 18524/10000) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) :=
  gapless_of_mem (ordered_interval hg hr) hJ

theorem certified : Target.Certified :=
  ⟨existence,fun _ hg hr _ hω => order_interval hg hr hω,drude,
    fun _ hg hr _ hω => transport_interval hg hr hω,
    fun _ hg => strong_phase hg,boundary⟩

end Bilayer.Solution
