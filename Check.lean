module

import Solution
-- Include the independently verified auxiliary results in the axiom audit.
import Bilayer.Below.Bind
import Bilayer.Below.CacheSmall
import Bilayer.Below.Contact.SmallPos
import Bilayer.Below.Expense.Grid
import Bilayer.Ladder.Space
import Bilayer.Layer.Fence
import Bilayer.Reduction.Block
import Bilayer.Six.Front22
import Bilayer.Six.Front31
import Bilayer.Six.Front32
import Bilayer.Six.Front40
import Bilayer.Six.Front41
import Bilayer.Spread.Close
import Bilayer.Triad.CrestBounds
import Bilayer.Triad.CrestEdge
import Bilayer.Triad.CrestReach
import Bilayer.Triad.Runs
meta import Lean

noncomputable section
open Bilayer Filter Topology

example : Target.Certified := Solution.certified
example : Target.OrderInterval := fun _ hg hr _ hω => Solution.order_interval hg hr hω
example : Target.TransportInterval := fun _ hg hr _ hω => Solution.transport_interval hg hr hω
example : Target.StrongInterval := fun _ hg => Solution.strong_phase hg
example : Target.BoundaryInterval := Solution.boundary

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (hr : g ≤ 1.8524) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω :=
  Solution.order_interval hg (by linarith) hω

example {g : ℝ} (hg : 0 ≤ g) (hr : g ≤ 1.8524) : g ∈ ordered :=
  Solution.ordered_interval hg (by linarith)

example {g J : ℝ} (hg : 0 ≤ g) (hr : g ≤ 1.8524) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) :=
  Solution.gapless_interval hg (by linarith) hJ

example {g : ℝ} {ω : State} (hg : 0 < g) (hω : Bulk g ω) :
    0.002723 - 27.813*g ≤ bragg ω :=
  Solution.order_positive_line hg hω

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (ht : g ≤ 0.000096) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω :=
  Solution.order_small hg ht hω

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (ht : g ≤ 0.0000835) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω :=
  Solution.order_small_middle hg ht hω

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (ht : g ≤ 0.0000619) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω :=
  Solution.order_small_inner hg ht hω

example {g J : ℝ} (hg : 0 ≤ g) (ht : g ≤ 0.0000979) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) :=
  Solution.gapless_small hg ht hJ

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (ht : g ≤ 0.0000493) (hω : Bulk g ω) :
    27/20000 ≤ bragg ω ∧
    ∀ a : Bool, ∃! D, Optical g ω (axis a) D ∧ 729/100000000 ≤ D :=
  Solution.weak_explicit hg ht hω

example {g : ℝ} {ω : State} (hl : 24266/1000000 ≤ g) (hr : g ≤ 18398/10000)
    (hω : Bulk g ω) (a : Bool) : ∃! D, Optical g ω (axis a) D ∧ 1/1562500 ≤ D :=
  Solution.middle_transport hl hr hω a

example {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      max (53658568/10^8 + g*(22341400/10^8)) (53328536/10^8 + g*(22529489/10^8)) <
        Order.binding u := Solution.ladder_energy hg

example {g : ℝ} (hg : 49752/10000 ≤ g) : UniformGap g (g-939/200) := Triplet.gap_below hg

example : Target.Existence := Solution.existence

example {g J : ℝ} (hg : 0 ≤ g) (hJ : 0 < J) (n : ℕ) :
    (∃ u, Ground (box n g) u) ∧
    (∀ u, Ground (box n g) u → Selected n g u ∧ Singlet u ∧
      ∀ v, Ground (box n g) v → ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧
    E₀ J g n < E₁ J g n := Solution.finite hg hJ n

example {g : ℝ} {ω : State} (hω : Bulk g ω) (α : ℝ × ℝ) :
    ∃! D, Optical g ω α D ∧ 0 ≤ D := Solution.optics hω α

example {g J : ℝ} (hg : 47/10 ≤ g) (hJ : 0 < J) :
    J*(g-939/200) ≤ E₁ J g 0 - E₀ J g 0 := Solution.side_two hg hJ

example {g : ℝ} (hg : 493/96 ≤ g) :
    UniformGap g (g-101/20) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J*(g-101/20) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ α : ℝ × ℝ, Optical g ω α 0 := Solution.strong hg

example {g : ℝ} (hg : 49752/10000 ≤ g) :
    UniformGap g (g-939/200) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J*(g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ α : ℝ × ℝ, Optical g ω α 0 := Solution.strong_sharp hg

example {g : ℝ} (h : g ∈ ordered) :
    ∃ a ∈ Set.Icc g (49752/10000 : ℝ), a ∈ frontier ordered :=
  Solution.boundary_from_order h

example : Target.Order → Target.Strong → Target.Boundary := boundary_of_phases

example {ω : State} (hω : Bulk 0 ω) : 27/20000 ≤ bragg ω :=
  Solution.order_zero hω

example :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ → ∀ ξ, Bulk g ξ →
      27/20000 ≤ bragg ξ :=
  Solution.order_weak

example {b : ℝ} (hb : b < 27/10000) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ → b ≤ bragg ξ :=
  Solution.order_positive_near hb

example {ω ξ : State} (hω : Bulk 0 ω) (hξ : Bulk 0 ξ) : bragg ω = bragg ξ :=
  Solution.same_zero hω hξ

example {ω : State} (hω : Bulk 0 ω) {ξ : ℝ → State}
    (hs : ∀ g : ℝ, 0 < g → Bulk g (ξ g)) :
    Tendsto (fun g => bragg (ξ g)) (𝓝[>] 0) (𝓝 (2*bragg ω)) :=
  Solution.right_limit hω hs

example {ω : State} (hω : Bulk 0 ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ →
      bragg ω + 27/40000 ≤ bragg ξ :=
  Solution.strict_jump hω

example {g : ℝ} {ω : State} {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
    (h : Approaches g N ψ ω) :
    Tendsto (fun k => Order.peak (ψ k)) atTop (𝓝 (bragg ω)) :=
  Solution.peak_limit h

example {g : ℝ} {ω : State} {F : Finset Cell} {M : ℕ}
    (hω : Bulk g ω) (hM : 0 < M) (hA : M^2 ≤ F.card) :
    moment ω F ≤ bragg ω + 5*(1+g)/M :=
  Solution.window_rate hω hM hA

example {g : ℝ} {ω : State} (hω : Bulk g ω) {D : ℕ → Finset Cell}
    (hd : Tendsto (fun k => (D k).card) atTop atTop) :
    Tendsto (fun k => moment ω (D k)) atTop (𝓝 (bragg ω)) :=
  Solution.all_windows hω hd

example {g : ℝ} (hg : 0 < g) {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
    (h : ∀ k, Ground (box (N k) g) (ψ k)) (hN : Tendsto N atTop atTop)
    {D : ℕ → Finset Cell} (hd : Tendsto (fun k => (D k).card) atTop atTop)
    (hi : ∀ᶠ k in atTop, Set.InjOn (wrap (N k)) (D k)) :
    Tendsto (fun k => Resolution.symmetric (D k) (ψ k)) atTop (𝓝 0) :=
  Solution.symmetric_vanishes hg h hN hd hi

example :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ →
      g ∈ ordered ∧ (∀ J : ℝ, 0 < J → Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0)) ∧
      ∀ ξ, Bulk g ξ → ∀ a : Bool, ∃! D, Optical g ξ (axis a) D ∧ 729/100000000 ≤ D :=
  Solution.weak_phase

example : Target.Drude := Solution.drude

example {g : ℝ} {ω : State} (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D := Solution.optical_lower hω a


example {g : ℝ} {ω : State} (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := Solution.order hl hr hω

example {g : ℝ} {ω : State} (hl : 24266/1000000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := Solution.order_middle hl hr hω

example {g : ℝ} {ω : State} (hl : 3/10 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Solution.order_inner hl hr hω

example {g : ℝ} {ω : State} (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000)
    (hω : Bulk g ω) (a : Bool) : ∃! D, Optical g ω (axis a) D ∧ 1/100000000 ≤ D :=
  Solution.ordered_transport hl hr hω a

example {g J : ℝ} (hl : 21948/1000000 ≤ g) (hr : g ≤ 18524/10000) (hJ : 0 < J) :
    Tendsto (fun n => E₁ J g n - E₀ J g n) atTop (𝓝 0) := Solution.gapless hl hr hJ

example : ∃ a ∈ Set.Icc (18524/10000 : ℝ) (49752/10000), a ∈ frontier ordered := Solution.boundary

example {g : ℝ} {ω : State} (hl : 1/4 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Solution.order_quarter hl hr hω

example {g : ℝ} {ω : State} (hl : 27735/1000000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) (a : Bool) :
    ∃! D, Optical g ω (axis a) D ∧ 1/250000 ≤ D := Solution.inner_transport hl hr hω a

example {g : ℝ} {ω : State} (hl : 27735/1000000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := Solution.order_extended hl hr hω

example {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      (66877850 + g*5754500)/100000000 < Order.binding u := Solution.energy hg

example {g : ℝ} (hg : 49752/10000 ≤ g) :
    (∀ n, ∀ u v, Ground (box n g) u → Ground (box n g) v →
      ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧ UniformGap g (g-939/200) ∧
    (∀ J : ℝ, 0 < J → ∀ n, J * (g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
    ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ a, Optical g ω (axis a) 0 :=
  Solution.strong_phase hg

example {g J : ℝ} (hg : 49752/10000 ≤ g) (hJ : 0 < J) (n : ℕ) :
    J*(1401/5000) ≤ E₁ J g n - E₀ J g n := Solution.uniform_margin_below hg hJ n

example {g J : ℝ} (hg : 5 ≤ g) (hJ : 0 < J) (n : ℕ) :
    J*(61/200) ≤ E₁ J g n - E₀ J g n := Solution.uniform_margin hg hJ n

#check Solution.order_extended
#print axioms Solution.order_extended
#check Solution.order_quarter
#print axioms Solution.order_quarter
#check Solution.inner_transport
#print axioms Solution.inner_transport
#check Solution.existence
#print axioms Solution.existence
#check Solution.finite
#print axioms Solution.finite
#check Solution.optics
#print axioms Solution.optics
#check Solution.side_two
#print axioms Solution.side_two
#check Solution.strong
#print axioms Solution.strong
#check Solution.no_order
#print axioms Solution.no_order
#check Solution.boundary_from_order
#print axioms Solution.boundary_from_order
#check bulk_subseq
#print axioms bulk_subseq
#check square_bragg
#print axioms square_bragg
#check box_bonds
#print axioms box_bonds
#check side_two
#print axioms side_two
#check edge_unique
#print axioms edge_unique
#check levels_iff
#print axioms levels_iff
#check Approaches.gapless
#print axioms Approaches.gapless
#check Optical.unique
#print axioms Optical.unique
#check boundary_of_phases
#print axioms boundary_of_phases
#check Triplet.gap_873
#print axioms Triplet.gap_873
#check Solution.drude
#print axioms Solution.drude
#check Solution.optical_lower
#print axioms Solution.optical_lower
#check RP.gaussian_t
#print axioms RP.gaussian_t
#check Response.positive_frequency
#print axioms Response.positive_frequency
#check Response.auxiliary
#print axioms Response.auxiliary
#check Response.finite_bound
#print axioms Response.finite_bound
#check Response.lower
#print axioms Response.lower
#check Solution.order
#print axioms Solution.order
#check Solution.order_middle
#print axioms Solution.order_middle
#check Solution.order_inner
#print axioms Solution.order_inner
#check Solution.ordered_transport
#print axioms Solution.ordered_transport
#check Solution.gapless_of_mem
#print axioms Solution.gapless_of_mem
#check Solution.gapless
#print axioms Solution.gapless
#check Solution.boundary
#print axioms Solution.boundary
#check Order.infrared
#print axioms Order.infrared
#check Order.filter_lower
#print axioms Order.filter_lower
#check Cert.eval_nonneg
#print axioms Cert.eval_nonneg
#check Order.pole_sum
#print axioms Order.pole_sum
#check Order.variational_152341
#print axioms Order.variational_152341
#check Triplet.paint_scaled
#print axioms Triplet.paint_scaled
#check Triplet.match_prod
#print axioms Triplet.match_prod
#check Triplet.seed_down
#print axioms Triplet.seed_down
#check Triplet.confined
#print axioms Triplet.confined
#check Triplet.improved_gap
#print axioms Triplet.improved_gap
#check Triplet.admissible_697
#print axioms Triplet.admissible_697
#check Triplet.gap_697
#print axioms Triplet.gap_697
#check Order.Angular.angular_explicit
#print axioms Order.Angular.angular_explicit
#check Order.shaped_filter
#print axioms Order.shaped_filter
#check Order.cross_moment
#print axioms Order.cross_moment
#check Sweep.evaluate
#print axioms Sweep.evaluate
#check Sweep.energy_of_steps
#print axioms Sweep.energy_of_steps
#check Sweep.atlas_layout
#print axioms Sweep.atlas_layout
#check Sweep.verified380
#print axioms Sweep.verified380
#check Sweep.verified520
#print axioms Sweep.verified520
#check Sweep.verified740
#print axioms Sweep.verified740
#check Sweep.verified980
#print axioms Sweep.verified980
#check Sweep.verified1180
#print axioms Sweep.verified1180
#check Sweep.verified1280
#print axioms Sweep.verified1280
#check Sweep.two_trial
#print axioms Sweep.two_trial
#check Triplet.common_eq
#print axioms Triplet.common_eq
#check Triplet.overlap_bound
#print axioms Triplet.overlap_bound
#check Triplet.balance_blocked
#print axioms Triplet.balance_blocked
#check Triplet.hop_blocked
#print axioms Triplet.hop_blocked
#check Triplet.net_total
#print axioms Triplet.net_total
#check Triplet.net_confined
#print axioms Triplet.net_confined
#check Triplet.gap_net
#print axioms Triplet.gap_net
#check Triplet.Contact.checked
#print axioms Triplet.Contact.checked
#check Triplet.gap_661
#print axioms Triplet.gap_661
#check Triplet.Cluster.even_scaled
#print axioms Triplet.Cluster.even_scaled
#check Triplet.Cluster.amp_trace_prod_sq
#print axioms Triplet.Cluster.amp_trace_prod_sq
#check Triplet.Cluster.pair_scatter
#print axioms Triplet.Cluster.pair_scatter
#check Triplet.Cluster.match_prod
#print axioms Triplet.Cluster.match_prod
#check Triplet.Cluster.monogamy
#print axioms Triplet.Cluster.monogamy
#check Triplet.Cluster.sum_traces
#print axioms Triplet.Cluster.sum_traces
#check Triplet.Cluster.sum_scattering
#print axioms Triplet.Cluster.sum_scattering
#check Triplet.Cluster.simpson
#print axioms Triplet.Cluster.simpson
#check Triplet.Cluster.joint_hop
#print axioms Triplet.Cluster.joint_hop
#check Triplet.Cluster.bill_internal
#print axioms Triplet.Cluster.bill_internal
#check Triplet.Cluster.Control.fixed
#print axioms Triplet.Cluster.Control.fixed
#check Triplet.Cluster.gap_of_column
#print axioms Triplet.Cluster.gap_of_column
#check Triplet.Cluster.residual_ground
#print axioms Triplet.Cluster.residual_ground
#check Triplet.Cluster.radial
#print axioms Triplet.Cluster.radial
#check Triplet.Cluster.necessary
#print axioms Triplet.Cluster.necessary
#check Triplet.Cluster.column_of_profile
#print axioms Triplet.Cluster.column_of_profile
#check Triplet.gap_595
#print axioms Triplet.gap_595
#check Triplet.Cluster.difference_profile
#print axioms Triplet.Cluster.difference_profile
#check Triplet.Cluster.residual_eq
#print axioms Triplet.Cluster.residual_eq
#check Triplet.Cluster.paired_hop
#print axioms Triplet.Cluster.paired_hop
#check Triplet.Cluster.reference_error
#print axioms Triplet.Cluster.reference_error
#check Triplet.Cluster.Tests.no_crossing
#print axioms Triplet.Cluster.Tests.no_crossing
#check Triplet.Cluster.Tests.gap
#print axioms Triplet.Cluster.Tests.gap
#check Triplet.Cluster.price_le
#print axioms Triplet.Cluster.price_le
#check Triplet.Cluster.Point.checked
#print axioms Triplet.Cluster.Point.checked
#check Triplet.Cluster.Point.tested
#print axioms Triplet.Cluster.Point.tested
#check Triplet.Cluster.Diagram.trace_loop
#print axioms Triplet.Cluster.Diagram.trace_loop
#check Triplet.Cluster.Diagram.trace_join
#print axioms Triplet.Cluster.Diagram.trace_join
#check Triplet.Cluster.Diagram.formula
#print axioms Triplet.Cluster.Diagram.formula
#check Triplet.Cluster.Diagram.hit_summed
#print axioms Triplet.Cluster.Diagram.hit_summed
#check Triplet.Cluster.Diagram.splice_exact
#print axioms Triplet.Cluster.Diagram.splice_exact
#check Triplet.Cluster.Diagram.read_contraction
#print axioms Triplet.Cluster.Diagram.read_contraction
#check Triplet.Cluster.Diagram.copies_collect
#print axioms Triplet.Cluster.Diagram.copies_collect
#check Triplet.Cluster.Diagram.calc_response
#print axioms Triplet.Cluster.Diagram.calc_response
#check Triplet.Cluster.Diagram.valid_trace_mul
#print axioms Triplet.Cluster.Diagram.valid_trace_mul
#check Triplet.Cluster.Diagram.valid_response
#print axioms Triplet.Cluster.Diagram.valid_response
#check Triplet.Cluster.Diagram.expansion
#print axioms Triplet.Cluster.Diagram.expansion
#check Triplet.Cluster.Diagram.residual_le
#print axioms Triplet.Cluster.Diagram.residual_le
#check Triplet.Cluster.Diagram.image_exact
#print axioms Triplet.Cluster.Diagram.image_exact
#check Triplet.Cluster.Diagram.error_le
#print axioms Triplet.Cluster.Diagram.error_le
#check Triplet.Cluster.Diagram.real_profile
#print axioms Triplet.Cluster.Diagram.real_profile
#check Triplet.Cluster.Diagram.control
#print axioms Triplet.Cluster.Diagram.control
#check Triplet.Cluster.Diagram.stable
#print axioms Triplet.Cluster.Diagram.stable
#check Triplet.Cluster.Diagram.Three.tested
#print axioms Triplet.Cluster.Diagram.Three.tested
#check Triplet.Cluster.Diagram.Three.certified
#print axioms Triplet.Cluster.Diagram.Three.certified
#check Triplet.Cluster.Diagram.Bulk3.valid
#print axioms Triplet.Cluster.Diagram.Bulk3.valid
#check Triplet.Cluster.Diagram.Bulk3.error_bound
#print axioms Triplet.Cluster.Diagram.Bulk3.error_bound
#check Triplet.Cluster.Diagram.Torus3.valid
#print axioms Triplet.Cluster.Diagram.Torus3.valid
#check Triplet.Cluster.Diagram.Torus3.error_bound
#print axioms Triplet.Cluster.Diagram.Torus3.error_bound
#check Triplet.Cluster.Diagram.Bulk3.sizes
#print axioms Triplet.Cluster.Diagram.Bulk3.sizes
#check Triplet.Cluster.Diagram.Torus3.sizes
#print axioms Triplet.Cluster.Diagram.Torus3.sizes
#check Triplet.Cluster.Diagram.bound_three
#print axioms Triplet.Cluster.Diagram.bound_three

#check Dynamic.probe_bound
#print axioms Dynamic.probe_bound
#check Dynamic.spectral_bound
#print axioms Dynamic.spectral_bound
#check Dynamic.fourier
#print axioms Dynamic.fourier
#check Dynamic.transfer
#print axioms Dynamic.transfer
#check Dynamic.alignment
#print axioms Dynamic.alignment
#check Dynamic.three_axes
#print axioms Dynamic.three_axes
#check Dynamic.flow_pair
#print axioms Dynamic.flow_pair
#check Dynamic.twoD_share
#print axioms Dynamic.twoD_share
#check Dynamic.comm_path
#print axioms Dynamic.comm_path
#check Dynamic.current_mixed
#print axioms Dynamic.current_mixed
#check Dynamic.derive_current
#print axioms Dynamic.derive_current
#check Dynamic.measure_two
#print axioms Dynamic.measure_two
#check Dynamic.measure_three
#print axioms Dynamic.measure_three
#check Dynamic.measured
#print axioms Dynamic.measured
#check Dynamic.mean_zero
#print axioms Dynamic.mean_zero
#check Dynamic.mean_two
#print axioms Dynamic.mean_two
#check Dynamic.mean_three
#print axioms Dynamic.mean_three
#check Dynamic.obs_joint
#print axioms Dynamic.obs_joint
#check Dynamic.Lin.val_ztwo
#print axioms Dynamic.Lin.val_ztwo
#check Dynamic.Lin.val_zthree
#print axioms Dynamic.Lin.val_zthree
#check Dynamic.Lin.row_val
#print axioms Dynamic.Lin.row_val
#check Dynamic.Lin.table320
#print axioms Dynamic.Lin.table320
#check Dynamic.Lin.table321
#print axioms Dynamic.Lin.table321
#check SquareBand.Gram.Format.positive
#print axioms SquareBand.Gram.Format.positive
#check Block.sector_positive
#print axioms Block.sector_positive
#check Block.plan_positive
#print axioms Block.plan_positive
#check Block.embed_nonneg
#print axioms Block.embed_nonneg
#check Block.render_rule
#print axioms Block.render_rule
#check Block.render_nonneg
#print axioms Block.render_nonneg
#check Block.middle_ok
#print axioms Block.middle_ok
#check Block.all_colors
#print axioms Block.all_colors
#check Block.eq_mask
#print axioms Block.eq_mask
#check Block.bits_act
#print axioms Block.bits_act
#check Block.move_word
#print axioms Block.move_word
#check Block.Route.pull_eq
#print axioms Block.Route.pull_eq
#check Block.ready0
#print axioms Block.ready0
#check Block.ready7
#print axioms Block.ready7
#check Block.Route.form_block
#print axioms Block.Route.form_block
#check Block.Route.to_color
#print axioms Block.Route.to_color
#check Block.pack_nonneg
#print axioms Block.pack_nonneg
#check Block.Route.pack_block
#print axioms Block.Route.pack_block
#check Block.Route.small_block
#print axioms Block.Route.small_block
#check Block.image_rule
#print axioms Block.image_rule
#check Block.gram_nonneg
#print axioms Block.gram_nonneg
#check Block.error_transfer
#print axioms Block.error_transfer
#check Block.tiny_ok
#print axioms Block.tiny_ok
#check Block.test_ok
#print axioms Block.test_ok
#check Block.certified
#print axioms Block.certified
#check Block.linear_nonneg
#print axioms Block.linear_nonneg
#check Block.Exchange.pair_nonneg
#print axioms Block.Exchange.pair_nonneg
#check Block.Exchange.bank0
#print axioms Block.Exchange.bank0
#check Block.Exchange.bank7
#print axioms Block.Exchange.bank7
#check Block.Exchange.armReady
#print axioms Block.Exchange.armReady
#check Block.Exchange.starReady
#print axioms Block.Exchange.starReady
#check Signal.cubic_ok
#print axioms Signal.cubic_ok
#check Signal.disk
#print axioms Signal.disk
#check Signal.quartic_ok
#print axioms Signal.quartic_ok
#check Signal.safe_ok
#print axioms Signal.safe_ok
#check Signal.rule_ok
#print axioms Signal.rule_ok
#check Signal.eval_atSign
#print axioms Signal.eval_atSign
#check Signal.Price.upper
#print axioms Signal.Price.upper
#check Signal.Price.lower
#print axioms Signal.Price.lower
#check Signal.moments_fee
#print axioms Signal.moments_fee
#check Signal.Price.plus_at
#print axioms Signal.Price.plus_at
#check Signal.Price.minus_at
#print axioms Signal.Price.minus_at
#check Signal.change_one
#print axioms Signal.change_one
#check Signal.sum_flat
#print axioms Signal.sum_flat
#check Signal.sum_slant
#print axioms Signal.sum_slant
#check Signal.Totals.sum_bound
#print axioms Signal.Totals.sum_bound
#check Signal.band_val
#print axioms Signal.band_val
#check Signal.moments_val
#print axioms Signal.moments_val
#check Sweep.verified0
#print axioms Sweep.verified0
#check Sweep.verified100
#print axioms Sweep.verified100
#check Sweep.verified190
#print axioms Sweep.verified190
#check Sweep.verified225
#print axioms Sweep.verified225
#check Sweep.verified280
#print axioms Sweep.verified280
#check Sweep.verified335
#print axioms Sweep.verified335
#check Sweep.verified1350
#print axioms Sweep.verified1350
#check Sweep.verified1410
#print axioms Sweep.verified1410
#check Sweep.verified1470
#print axioms Sweep.verified1470
#check Sweep.verified1510
#print axioms Sweep.verified1510
#check Sweep.verified1550
#print axioms Sweep.verified1550
#check Sweep.verified1610
#print axioms Sweep.verified1610
#check Signal.one_abs
#print axioms Signal.one_abs
#check Signal.scalar_sq
#print axioms Signal.scalar_sq
#check Signal.obs_abs
#print axioms Signal.obs_abs
#check Signal.obs_plane
#print axioms Signal.obs_plane
#check Signal.obs_rung
#print axioms Signal.obs_rung
#check Signal.pair
#print axioms Signal.pair
#check Signal.point_holds
#print axioms Signal.point_holds
#check Signal.Blend.identity
#print axioms Signal.Blend.identity
#check Signal.Blend.expand
#print axioms Signal.Blend.expand
#check Signal.Blend.min_val
#print axioms Signal.Blend.min_val
#check Signal.Blend.test_ok
#print axioms Signal.Blend.test_ok
#check Signal.Blend.line_le
#print axioms Signal.Blend.line_le
#check Signal.Blend.solve
#print axioms Signal.Blend.solve
#check Signal.Blend.interval
#print axioms Signal.Blend.interval
#check Signal.W205.holds
#print axioms Signal.W205.holds
#check Signal.W208.holds
#print axioms Signal.W208.holds
#check Signal.interval205
#print axioms Signal.interval205
#check Signal.W215.holds
#print axioms Signal.W215.holds
#check Signal.interval208
#print axioms Signal.interval208
#check Signal.W225.holds
#print axioms Signal.W225.holds
#check Signal.interval215
#print axioms Signal.interval215
#check Signal.W250.holds
#print axioms Signal.W250.holds
#check Signal.interval225
#print axioms Signal.interval225
#check Signal.W300.holds
#print axioms Signal.W300.holds
#check Signal.interval250
#print axioms Signal.interval250
#check Signal.W415.holds
#print axioms Signal.W415.holds
#check Signal.interval300
#print axioms Signal.interval300
#check Signal.W1220.holds
#print axioms Signal.W1220.holds
#check Signal.W1370.holds
#print axioms Signal.W1370.holds
#check Signal.interval1220
#print axioms Signal.interval1220
#check Signal.W1500.holds
#print axioms Signal.W1500.holds
#check Signal.interval1370
#print axioms Signal.interval1370
#check Signal.W1535.holds
#print axioms Signal.W1535.holds
#check Signal.interval1500
#print axioms Signal.interval1500
#check Signal.W1550.holds
#print axioms Signal.W1550.holds
#check Signal.interval1535
#print axioms Signal.interval1535
#check Signal.inner_band
#print axioms Signal.inner_band
#check Signal.middle_band
#print axioms Signal.middle_band
#check Signal.outer_band
#print axioms Signal.outer_band
#check Signal.quarter
#print axioms Signal.quarter
#check Signal.band_ordered
#print axioms Signal.band_ordered
#check Triplet.Cluster.amp_reflectPair
#print axioms Triplet.Cluster.amp_reflectPair
#check Triplet.Cluster.total_reflectPair
#print axioms Triplet.Cluster.total_reflectPair
#check Triplet.Cluster.recoil_eq
#print axioms Triplet.Cluster.recoil_eq
#check Triplet.Cluster.recoil_le
#print axioms Triplet.Cluster.recoil_le
#check Triplet.Cluster.reduced_inverse
#print axioms Triplet.Cluster.reduced_inverse
#check Triplet.Cluster.reduced_match
#print axioms Triplet.Cluster.reduced_match
#check Triplet.Cluster.reduced_single
#print axioms Triplet.Cluster.reduced_single
#check Triplet.Cluster.reduced_internal
#print axioms Triplet.Cluster.reduced_internal
#check Triplet.Cluster.Control.fixed_tight
#print axioms Triplet.Cluster.Control.fixed_tight
#check Triplet.Cluster.required
#print axioms Triplet.Cluster.required
#check Triplet.Cluster.terminal_tight
#print axioms Triplet.Cluster.terminal_tight
#check Triplet.Cluster.tight_le
#print axioms Triplet.Cluster.tight_le
#check Triplet.Cluster.Diagram.no_exit
#print axioms Triplet.Cluster.Diagram.no_exit
#check Triplet.Cluster.Diagram.stable_tight
#print axioms Triplet.Cluster.Diagram.stable_tight
#check Triplet.Cluster.Diagram.Tilt.tested
#print axioms Triplet.Cluster.Diagram.Tilt.tested
#check Triplet.Cluster.Diagram.Tilt.certified
#print axioms Triplet.Cluster.Diagram.Tilt.certified
#check Triplet.Cluster.Diagram.bound_tilt
#print axioms Triplet.Cluster.Diagram.bound_tilt
#check Triplet.gap_tilt
#print axioms Triplet.gap_tilt
#check Triplet.Cluster.Diagram.Compact.pt_move
#print axioms Triplet.Cluster.Diagram.Compact.pt_move
#check Triplet.Cluster.Diagram.Compact.decode_move
#print axioms Triplet.Cluster.Diagram.Compact.decode_move
#check Triplet.Cluster.Diagram.Compact.val_normPairs
#print axioms Triplet.Cluster.Diagram.Compact.val_normPairs
#check Triplet.Cluster.Diagram.Compact.setOrigin_eq
#print axioms Triplet.Cluster.Diagram.Compact.setOrigin_eq
#check Triplet.Cluster.Diagram.Compact.join_eq
#print axioms Triplet.Cluster.Diagram.Compact.join_eq
#check Triplet.Cluster.Diagram.Compact.decode_cross
#print axioms Triplet.Cluster.Diagram.Compact.decode_cross
#check Triplet.Cluster.Diagram.Compact.table_contract
#print axioms Triplet.Cluster.Diagram.Compact.table_contract
#check Triplet.Cluster.Diagram.Compact.value_gathered
#print axioms Triplet.Cluster.Diagram.Compact.value_gathered
#check Triplet.Cluster.Diagram.Compact.mark_eq
#print axioms Triplet.Cluster.Diagram.Compact.mark_eq
#check Triplet.Cluster.Diagram.Compact.expand_response
#print axioms Triplet.Cluster.Diagram.Compact.expand_response
#check Triplet.Cluster.Diagram.Compact.calc_seriesAt
#print axioms Triplet.Cluster.Diagram.Compact.calc_seriesAt
#check Triplet.Cluster.Diagram.Compact.exact_image
#print axioms Triplet.Cluster.Diagram.Compact.exact_image
#check Triplet.Cluster.Diagram.Compact.shifted_eq
#print axioms Triplet.Cluster.Diagram.Compact.shifted_eq
#check Triplet.Cluster.Diagram.Compact.chunk_cost
#print axioms Triplet.Cluster.Diagram.Compact.chunk_cost
#check Triplet.Cluster.Diagram.Compact.residual_cost
#print axioms Triplet.Cluster.Diagram.Compact.residual_cost
#check Triplet.Cluster.Diagram.Compact.expand_input
#print axioms Triplet.Cluster.Diagram.Compact.expand_input
#check Triplet.Cluster.Diagram.Compact.control_input
#print axioms Triplet.Cluster.Diagram.Compact.control_input
#check Triplet.Cluster.Diagram.Compact.value_merge
#print axioms Triplet.Cluster.Diagram.Compact.value_merge
#check Triplet.Cluster.Diagram.Compact.Represents.split
#print axioms Triplet.Cluster.Diagram.Compact.Represents.split
#check Triplet.Cluster.Diagram.Compact.LowBound.bound
#print axioms Triplet.Cluster.Diagram.Compact.LowBound.bound
#check Triplet.Cluster.Diagram.Compact.residual_joined
#print axioms Triplet.Cluster.Diagram.Compact.residual_joined
#check Triplet.Cluster.Diagram.Compact.combined_criterion
#print axioms Triplet.Cluster.Diagram.Compact.combined_criterion
#check Triplet.Cluster.Diagram.Compact.Side4.lower
#print axioms Triplet.Cluster.Diagram.Compact.Side4.lower
#check Triplet.Cluster.Diagram.Compact.Large4.lower
#print axioms Triplet.Cluster.Diagram.Compact.Large4.lower
#check Triplet.Cluster.Diagram.Compact.for_positive
#print axioms Triplet.Cluster.Diagram.Compact.for_positive
#check Triplet.Cluster.Diagram.Four.tested
#print axioms Triplet.Cluster.Diagram.Four.tested
#check Triplet.gap_four
#print axioms Triplet.gap_four
#check Triplet.Cluster.Diagram.Weighted.matched
#print axioms Triplet.Cluster.Diagram.Weighted.matched
#check Triplet.Cluster.Diagram.Weighted.paid_hops
#print axioms Triplet.Cluster.Diagram.Weighted.paid_hops
#check Triplet.Cluster.Diagram.Weighted.LocalMatch.recover
#print axioms Triplet.Cluster.Diagram.Weighted.LocalMatch.recover
#check Triplet.Cluster.Diagram.Weighted.calc_column
#print axioms Triplet.Cluster.Diagram.Weighted.calc_column
#check Triplet.Cluster.Diagram.Weighted.paid_column
#print axioms Triplet.Cluster.Diagram.Weighted.paid_column
#check Triplet.Cluster.Diagram.Weighted.Ready.effect_eq
#print axioms Triplet.Cluster.Diagram.Weighted.Ready.effect_eq
#check Triplet.Cluster.Diagram.Weighted.Ready.profile
#print axioms Triplet.Cluster.Diagram.Weighted.Ready.profile
#check Triplet.Cluster.Diagram.Weighted.Ready.error
#print axioms Triplet.Cluster.Diagram.Weighted.Ready.error
#check Triplet.Cluster.Diagram.Weighted.gap_from_rows
#print axioms Triplet.Cluster.Diagram.Weighted.gap_from_rows
#check Triplet.Cluster.Diagram.Weighted.stable_sloped
#print axioms Triplet.Cluster.Diagram.Weighted.stable_sloped
#check Triplet.Cluster.Diagram.Weighted.sloped_gap
#print axioms Triplet.Cluster.Diagram.Weighted.sloped_gap
#check Triplet.Cluster.Diagram.Weighted.start_barrier
#print axioms Triplet.Cluster.Diagram.Weighted.start_barrier
#check Triplet.Cluster.Diagram.Weighted.Small5.Near.lower
#print axioms Triplet.Cluster.Diagram.Weighted.Small5.Near.lower
#check Triplet.Cluster.Diagram.Weighted.Wide5.Near.lower
#print axioms Triplet.Cluster.Diagram.Weighted.Wide5.Near.lower
#check Triplet.Cluster.Diagram.Weighted.Small5.Sharp.lower
#print axioms Triplet.Cluster.Diagram.Weighted.Small5.Sharp.lower
#check Triplet.Cluster.Diagram.Weighted.Wide5.Sharp.lower
#print axioms Triplet.Cluster.Diagram.Weighted.Wide5.Sharp.lower
#check Triplet.Cluster.Spin.spin_one_star
#print axioms Triplet.Cluster.Spin.spin_one_star
#check Triplet.Cluster.Spin.joint_star
#print axioms Triplet.Cluster.Spin.joint_star
#check Triplet.Cluster.Spin.direct_norm
#print axioms Triplet.Cluster.Spin.direct_norm
#check Triplet.Cluster.Spin.one_edge
#print axioms Triplet.Cluster.Spin.one_edge
#check Triplet.Cluster.Spin.fixed_tight
#print axioms Triplet.Cluster.Spin.fixed_tight
#check Triplet.Cluster.Spin.required
#print axioms Triplet.Cluster.Spin.required
#check Triplet.Cluster.Spin.terminal_tight
#print axioms Triplet.Cluster.Spin.terminal_tight
#check Triplet.Cluster.Spin.sloped_gap
#print axioms Triplet.Cluster.Spin.sloped_gap
#check Triplet.Cluster.Spin.Small5Entry.lower
#print axioms Triplet.Cluster.Spin.Small5Entry.lower
#check Triplet.Cluster.Spin.Wide5Entry.lower
#print axioms Triplet.Cluster.Spin.Wide5Entry.lower
#check Triplet.Cluster.Spin.Small5Target.lower
#print axioms Triplet.Cluster.Spin.Small5Target.lower
#check Triplet.Cluster.Spin.Wide5Target.lower
#print axioms Triplet.Cluster.Spin.Wide5Target.lower
#check Triplet.gap_five
#print axioms Triplet.gap_five
#check Triplet.gap_five_sharp
#print axioms Triplet.gap_five_sharp
#check Triplet.gap_spin
#print axioms Triplet.gap_spin
#check Triplet.gap_spin_sharp
#print axioms Triplet.gap_spin_sharp
#check Solution.strong_sharp
#print axioms Solution.strong_sharp
#check Range.trial_envelope
#print axioms Range.trial_envelope
#check Range.Masked.parts
#print axioms Range.Masked.parts
#check Range.in_chart
#print axioms Range.in_chart
#check Range.sound
#print axioms Range.sound
#check Range.from_mask
#print axioms Range.from_mask
#check Range.pulseVal_eq
#print axioms Range.pulseVal_eq
#check Range.run_eq
#print axioms Range.run_eq
#check Range.on_link
#print axioms Range.on_link
#check Range.full_mass
#print axioms Range.full_mass
#check Range.long_trial
#print axioms Range.long_trial
#check Range.sum_paths
#print axioms Range.sum_paths
#check Range.Receipt.add
#print axioms Range.Receipt.add
#check Range.Receipt.finish
#print axioms Range.Receipt.finish
#check Range.proven1610
#print axioms Range.proven1610
#check Range.proven190
#print axioms Range.proven190
#check Signal.Blend.long_interval
#print axioms Signal.Blend.long_interval
#check Signal.Extended.inner_band
#print axioms Signal.Extended.inner_band
#check Signal.Extended.middle_band
#print axioms Signal.Extended.middle_band
#check Signal.Extended.outer_band
#print axioms Signal.Extended.outer_band
#check Signal.Extended.band_ordered
#print axioms Signal.Extended.band_ordered
#check Signal.long_186
#print axioms Signal.long_186
#check Signal.long_187
#print axioms Signal.long_187
#check Signal.long_190
#print axioms Signal.long_190
#check Signal.long_197
#print axioms Signal.long_197
#check Signal.long_205
#print axioms Signal.long_205
#check Signal.long_211
#print axioms Signal.long_211
#check Signal.long_215
#print axioms Signal.long_215
#check Signal.long_225
#print axioms Signal.long_225
#check Signal.long_1500
#print axioms Signal.long_1500
#check Signal.long_1535
#print axioms Signal.long_1535
#check Signal.long_1550
#print axioms Signal.long_1550
#check Signal.long_1564
#print axioms Signal.long_1564
#check Signal.long_1580
#print axioms Signal.long_1580
#check Signal.long_1591
#print axioms Signal.long_1591
#check Signal.W186.holds
#print axioms Signal.W186.holds
#check Signal.W187.holds
#print axioms Signal.W187.holds
#check Signal.W190.holds
#print axioms Signal.W190.holds
#check Signal.W197.holds
#print axioms Signal.W197.holds
#check Signal.W211.holds
#print axioms Signal.W211.holds
#check Signal.W1564.holds
#print axioms Signal.W1564.holds
#check Signal.W1580.holds
#print axioms Signal.W1580.holds
#check Signal.W1591.holds
#print axioms Signal.W1591.holds
#check Signal.W1607.holds
#print axioms Signal.W1607.holds
#check Signal.Height.table330
#print axioms Signal.Height.table330
#check Signal.Height.table331
#print axioms Signal.Height.table331
#check Signal.Relaxed.cubic_ok
#print axioms Signal.Relaxed.cubic_ok
#check Signal.Relaxed.safe_ok
#print axioms Signal.Relaxed.safe_ok
#check Signal.Relaxed.rule_ok
#print axioms Signal.Relaxed.rule_ok
#check Signal.Price.high
#print axioms Signal.Price.high
#check Signal.Price.low
#print axioms Signal.Price.low
#check Signal.Height.expanded_eq
#print axioms Signal.Height.expanded_eq
#check Signal.Further.inner_band
#print axioms Signal.Further.inner_band
#check Signal.Further.middle_band
#print axioms Signal.Further.middle_band
#check Signal.Further.outer_band
#print axioms Signal.Further.outer_band
#check Signal.Further.band_ordered
#print axioms Signal.Further.band_ordered
#check Signal.extra_138
#print axioms Signal.extra_138
#check Signal.extra_140
#print axioms Signal.extra_140
#check Signal.extra_144
#print axioms Signal.extra_144
#check Signal.extra_146
#print axioms Signal.extra_146
#check Signal.extra_158
#print axioms Signal.extra_158
#check Signal.extra_183
#print axioms Signal.extra_183
#check Signal.extra_1562
#print axioms Signal.extra_1562
#check Signal.extra_1581
#print axioms Signal.extra_1581
#check Signal.extra_1603
#print axioms Signal.extra_1603
#check Signal.extra_1616
#print axioms Signal.extra_1616
#check Signal.W140.holds
#print axioms Signal.W140.holds
#check Signal.W138.holds
#print axioms Signal.W138.holds
#check Signal.W144.holds
#print axioms Signal.W144.holds
#check Signal.W146.holds
#print axioms Signal.W146.holds
#check Signal.W158.holds
#print axioms Signal.W158.holds
#check Signal.W183.holds
#print axioms Signal.W183.holds
#check Signal.W212.holds
#print axioms Signal.W212.holds
#check Signal.W1562.holds
#print axioms Signal.W1562.holds
#check Signal.W1581.holds
#print axioms Signal.W1581.holds
#check Signal.W1603.holds
#print axioms Signal.W1603.holds
#check Signal.W1616.holds
#print axioms Signal.W1616.holds
#check Signal.W1618.holds
#print axioms Signal.W1618.holds
#check Triplet.Cluster.Corner.bridge
#print axioms Triplet.Cluster.Corner.bridge
#check Triplet.Cluster.Corner.diagonal
#print axioms Triplet.Cluster.Corner.diagonal
#check Triplet.Cluster.Corner.across
#print axioms Triplet.Cluster.Corner.across
#check Triplet.Cluster.Corner.trimmed_reserve
#print axioms Triplet.Cluster.Corner.trimmed_reserve
#check Triplet.Cluster.Corner.open_refund
#print axioms Triplet.Cluster.Corner.open_refund
#check Triplet.Cluster.Corner.one_charge
#print axioms Triplet.Cluster.Corner.one_charge
#check Triplet.Cluster.Corner.both_charge
#print axioms Triplet.Cluster.Corner.both_charge
#check Triplet.Cluster.Corner.targets_size
#print axioms Triplet.Cluster.Corner.targets_size
#check Triplet.Cluster.Corner.without_kept
#print axioms Triplet.Cluster.Corner.without_kept
#check Triplet.Cluster.Corner.root_move
#print axioms Triplet.Cluster.Corner.root_move
#check Triplet.Cluster.Corner.root_result
#print axioms Triplet.Cluster.Corner.root_result
#check Triplet.Cluster.Corner.fixed_cost
#print axioms Triplet.Cluster.Corner.fixed_cost
#check Triplet.Cluster.Corner.integral_tight
#print axioms Triplet.Cluster.Corner.integral_tight
#check Triplet.Cluster.Corner.terminal_tight
#print axioms Triplet.Cluster.Corner.terminal_tight
#check Triplet.Cluster.Corner.cut_le
#print axioms Triplet.Cluster.Corner.cut_le
#check Triplet.Cluster.Corner.tight_le
#print axioms Triplet.Cluster.Corner.tight_le
#check Triplet.Cluster.Corner.stable_sloped
#print axioms Triplet.Cluster.Corner.stable_sloped
#check Triplet.Cluster.Corner.sloped_gap
#print axioms Triplet.Cluster.Corner.sloped_gap
#check Triplet.Cluster.Corner.Wide5Turn.tested
#print axioms Triplet.Cluster.Corner.Wide5Turn.tested
#check Triplet.Cluster.Corner.Small5Turn.tested
#print axioms Triplet.Cluster.Corner.Small5Turn.tested
#check Triplet.Cluster.Corner.Wide5Bend.tested
#print axioms Triplet.Cluster.Corner.Wide5Bend.tested
#check Triplet.Cluster.Corner.Small5Bend.tested
#print axioms Triplet.Cluster.Corner.Small5Bend.tested
#check Triplet.Cluster.Corner.for_positive
#print axioms Triplet.Cluster.Corner.for_positive
#check Triplet.Cluster.Corner.for_positive_sharp
#print axioms Triplet.Cluster.Corner.for_positive_sharp
#check Triplet.gap_corner
#print axioms Triplet.gap_corner
#check Triplet.gap_corner_sharp
#print axioms Triplet.gap_corner_sharp
#check Triplet.Cluster.Paths.against
#print axioms Triplet.Cluster.Paths.against
#check Triplet.Cluster.Paths.counts
#print axioms Triplet.Cluster.Paths.counts
#check Triplet.Cluster.Paths.clean
#print axioms Triplet.Cluster.Paths.clean
#check Triplet.Cluster.Paths.blocked_le
#print axioms Triplet.Cluster.Paths.blocked_le
#check Triplet.Cluster.Paths.occupied
#print axioms Triplet.Cluster.Paths.occupied
#check Triplet.Cluster.Paths.vacant
#print axioms Triplet.Cluster.Paths.vacant
#check Triplet.Cluster.Paths.price_left
#print axioms Triplet.Cluster.Paths.price_left
#check Triplet.Cluster.Paths.movement
#print axioms Triplet.Cluster.Paths.movement
#check Triplet.Cluster.Paths.fixed_estimate
#print axioms Triplet.Cluster.Paths.fixed_estimate
#check Triplet.Cluster.Paths.integral_tight
#print axioms Triplet.Cluster.Paths.integral_tight
#check Triplet.Cluster.Paths.terminal_tight
#print axioms Triplet.Cluster.Paths.terminal_tight
#check Triplet.Cluster.Paths.cut2_le
#print axioms Triplet.Cluster.Paths.cut2_le
#check Triplet.Cluster.Paths.stable_sloped
#print axioms Triplet.Cluster.Paths.stable_sloped
#check Triplet.Cluster.Paths.picked_card
#print axioms Triplet.Cluster.Paths.picked_card
#check Triplet.Cluster.Paths.walks_card
#print axioms Triplet.Cluster.Paths.walks_card
#check Triplet.Cluster.Paths.packet_eq
#print axioms Triplet.Cluster.Paths.packet_eq
#check Triplet.Cluster.Paths.remainder_le
#print axioms Triplet.Cluster.Paths.remainder_le
#check Triplet.Cluster.Paths.wide_eq
#print axioms Triplet.Cluster.Paths.wide_eq
#check Triplet.Cluster.Paths.folded_eq
#print axioms Triplet.Cluster.Paths.folded_eq
#check Triplet.Cluster.Paths.origin
#print axioms Triplet.Cluster.Paths.origin
#check Triplet.Cluster.Paths.improved
#print axioms Triplet.Cluster.Paths.improved
#check Triplet.Cluster.Paths.sloped_gap
#print axioms Triplet.Cluster.Paths.sloped_gap
#check Triplet.Cluster.Paths.Small5Step.tested
#print axioms Triplet.Cluster.Paths.Small5Step.tested
#check Triplet.Cluster.Paths.Wide5Step.tested
#print axioms Triplet.Cluster.Paths.Wide5Step.tested
#check Triplet.Cluster.Paths.Small5Reach.tested
#print axioms Triplet.Cluster.Paths.Small5Reach.tested
#check Triplet.Cluster.Paths.Wide5Reach.tested
#print axioms Triplet.Cluster.Paths.Wide5Reach.tested
#check Triplet.Cluster.Paths.for_positive
#print axioms Triplet.Cluster.Paths.for_positive
#check Triplet.Cluster.Paths.for_positive_sharp
#print axioms Triplet.Cluster.Paths.for_positive_sharp
#check Triplet.gap_paths
#print axioms Triplet.gap_paths
#check Triplet.gap_paths_sharp
#print axioms Triplet.gap_paths_sharp
#check Dynamic.Fourth.measure_four
#print axioms Dynamic.Fourth.measure_four
#check Dynamic.Fourth.around_four
#print axioms Dynamic.Fourth.around_four
#check Dynamic.Fourth.table400
#print axioms Dynamic.Fourth.table400
#check Dynamic.Fourth.row_four
#print axioms Dynamic.Fourth.row_four
#check Quintic.contact
#print axioms Quintic.contact
#check Quintic.Form.test_zero
#print axioms Quintic.Form.test_zero
#check Quintic.lift
#print axioms Quintic.lift
#check Quintic.upper
#print axioms Quintic.upper
#check Quintic.lower
#print axioms Quintic.lower
#check Quintic.spectral_bound
#print axioms Quintic.spectral_bound
#check Quintic.fee_bound
#print axioms Quintic.fee_bound
#check Quintic.sum_bound
#print axioms Quintic.sum_bound
#check Quintic.positive_pair
#print axioms Quintic.positive_pair
#check Quintic.certify
#print axioms Quintic.certify
#check Quintic.test_ok
#print axioms Quintic.test_ok
#check Quintic.long_interval
#print axioms Quintic.long_interval
#check Quintic.inner_band
#print axioms Quintic.inner_band
#check Quintic.middle_band
#print axioms Quintic.middle_band
#check Quintic.outer_band
#print axioms Quintic.outer_band
#check Quintic.band_ordered
#print axioms Quintic.band_ordered
#check Triplet.Cluster.Diagram.Slices.clean_leaf
#print axioms Triplet.Cluster.Diagram.Slices.clean_leaf
#check Triplet.Cluster.Diagram.Slices.deep_leaf
#print axioms Triplet.Cluster.Diagram.Slices.deep_leaf
#check Triplet.Cluster.Diagram.Slices.gap_mask
#print axioms Triplet.Cluster.Diagram.Slices.gap_mask
#check Triplet.Cluster.Counted.gap_of_projected
#print axioms Triplet.Cluster.Counted.gap_of_projected
#check Triplet.Cluster.Counted.one_fixed
#print axioms Triplet.Cluster.Counted.one_fixed
#check Triplet.Cluster.Counted.project_sum
#print axioms Triplet.Cluster.Counted.project_sum
#check Triplet.Cluster.Counted.strip_return
#print axioms Triplet.Cluster.Counted.strip_return
#check Triplet.Cluster.Counted.pair_charge
#print axioms Triplet.Cluster.Counted.pair_charge
#check Triplet.Cluster.Counted.small_column
#print axioms Triplet.Cluster.Counted.small_column
#check Triplet.Cluster.Counted.bound
#print axioms Triplet.Cluster.Counted.bound
#check Triplet.Cluster.Counted.stable_counted
#print axioms Triplet.Cluster.Counted.stable_counted
#check Triplet.Cluster.Diagram.Slices.gap_counted
#print axioms Triplet.Cluster.Diagram.Slices.gap_counted
#check Triplet.gap_six
#print axioms Triplet.gap_six
#check Triplet.gap_six_sharp
#print axioms Triplet.gap_six_sharp
#check Triplet.gap_counted
#print axioms Triplet.gap_counted
#check Triplet.gap_counted_sharp
#print axioms Triplet.gap_counted_sharp
#check Wide.positive_pair
#print axioms Wide.positive_pair
#check Wide.positive_three
#print axioms Wide.positive_three
#check Wide.band100
#print axioms Wide.band100
#check Wide.band101
#print axioms Wide.band101
#check Wide.band104
#print axioms Wide.band104
#check Wide.band105
#print axioms Wide.band105
#check Wide.band112
#print axioms Wide.band112
#check Wide.band119
#print axioms Wide.band119
#check Wide.band1636
#print axioms Wide.band1636
#check Wide.band1644
#print axioms Wide.band1644
#check Wide.band1664
#print axioms Wide.band1664
#check Wide.inner_band
#print axioms Wide.inner_band
#check Wide.middle_band
#print axioms Wide.middle_band
#check Wide.outer_band
#print axioms Wide.outer_band
#check Wide.band_ordered
#print axioms Wide.band_ordered
#check Station.no_cost
#print axioms Station.no_cost
#check Station.constraint_zero
#print axioms Station.constraint_zero
#check Station.table340
#print axioms Station.table340
#check Station.table341
#print axioms Station.table341
#check Station.accepted
#print axioms Station.accepted
#check Station.account_val
#print axioms Station.account_val
#check Station.inner_band
#print axioms Station.inner_band
#check Station.middle_band
#print axioms Station.middle_band
#check Station.outer_band
#print axioms Station.outer_band
#check Station.band_ordered
#print axioms Station.band_ordered
#check Station.band94
#print axioms Station.band94
#check Station.band95
#print axioms Station.band95
#check Station.band98
#print axioms Station.band98
#check Station.band99
#print axioms Station.band99
#check Station.band103
#print axioms Station.band103
#check Station.band106
#print axioms Station.band106
#check Station.band107
#print axioms Station.band107
#check Station.band1644
#print axioms Station.band1644
#check Station.band1653
#print axioms Station.band1653
#check Station.band1664
#print axioms Station.band1664
#check Station.band1673
#print axioms Station.band1673
#check Station.band1680
#print axioms Station.band1680
#check Range.proven98
#print axioms Range.proven98
#check Range.proven1677
#print axioms Range.proven1677
#check Triplet.Cluster.Diagram.Overlap.joined_sq
#print axioms Triplet.Cluster.Diagram.Overlap.joined_sq
#check Triplet.Cluster.Diagram.Overlap.joined_zero
#print axioms Triplet.Cluster.Diagram.Overlap.joined_zero
#check Triplet.Cluster.Diagram.Overlap.scaled_le
#print axioms Triplet.Cluster.Diagram.Overlap.scaled_le
#check Triplet.Cluster.Diagram.Overlap.grouped_bound
#print axioms Triplet.Cluster.Diagram.Overlap.grouped_bound
#check Triplet.Cluster.Diagram.Overlap.improved
#print axioms Triplet.Cluster.Diagram.Overlap.improved
#check Triplet.Cluster.Diagram.Overlap.Same.invoice_eq
#print axioms Triplet.Cluster.Diagram.Overlap.Same.invoice_eq
#check Triplet.Cluster.Diagram.Overlap.response_valid
#print axioms Triplet.Cluster.Diagram.Overlap.response_valid
#check Triplet.Cluster.Diagram.Overlap.error_grouped
#print axioms Triplet.Cluster.Diagram.Overlap.error_grouped
#check Triplet.Cluster.Diagram.Overlap.gap_overlap
#print axioms Triplet.Cluster.Diagram.Overlap.gap_overlap
#check Triplet.gap_overlap
#print axioms Triplet.gap_overlap
#check Triplet.gap_overlap_sharp
#print axioms Triplet.gap_overlap_sharp
#check Angular.diagonal_sum
#print axioms Angular.diagonal_sum
#check Angular.sum_cos_cos
#print axioms Angular.sum_cos_cos
#check Angular.weight_bounds
#print axioms Angular.weight_bounds
#check Angular.mean_sum
#print axioms Angular.mean_sum
#check Angular.plus_at
#print axioms Angular.plus_at
#check Angular.minus_at
#print axioms Angular.minus_at
#check Angular.sum_bound
#print axioms Angular.sum_bound
#check Angular.diagonal_measured
#print axioms Angular.diagonal_measured
#check Angular.row_val
#print axioms Angular.row_val
#check Angular.account_val
#print axioms Angular.account_val
#check Angular.accepted
#print axioms Angular.accepted
#check Angular.inner_band
#print axioms Angular.inner_band
#check Angular.middle_band
#print axioms Angular.middle_band
#check Angular.outer_band
#print axioms Angular.outer_band
#check Angular.band_ordered
#print axioms Angular.band_ordered
#check Angular.band85
#print axioms Angular.band85
#check Angular.band86
#print axioms Angular.band86
#check Angular.band87
#print axioms Angular.band87
#check Angular.band89
#print axioms Angular.band89
#check Angular.band90
#print axioms Angular.band90
#check Angular.band91
#print axioms Angular.band91
#check Angular.band94
#print axioms Angular.band94
#check Angular.band98
#print axioms Angular.band98
#check Angular.band99
#print axioms Angular.band99
#check Angular.band101
#print axioms Angular.band101
#check Angular.band1653
#print axioms Angular.band1653
#check Angular.band1655
#print axioms Angular.band1655
#check Angular.band1666
#print axioms Angular.band1666
#check Angular.band1675
#print axioms Angular.band1675
#check Angular.band1681
#print axioms Angular.band1681
#check Triplet.Cluster.Adjacent.clean_joint
#print axioms Triplet.Cluster.Adjacent.clean_joint
#check Triplet.Cluster.Adjacent.single_joint
#print axioms Triplet.Cluster.Adjacent.single_joint
#check Triplet.Cluster.Adjacent.trade_open
#print axioms Triplet.Cluster.Adjacent.trade_open
#check Triplet.Cluster.Adjacent.trade_closed
#print axioms Triplet.Cluster.Adjacent.trade_closed
#check Triplet.Cluster.Adjacent.stable
#print axioms Triplet.Cluster.Adjacent.stable
#check Triplet.Cluster.Diagram.Overlap.gap_adjacent
#print axioms Triplet.Cluster.Diagram.Overlap.gap_adjacent
#check Triplet.gap_adjacent
#print axioms Triplet.gap_adjacent
#check Triplet.gap_adjacent_sharp
#print axioms Triplet.gap_adjacent_sharp
#check Triplet.Cluster.Marker.marked_bound
#print axioms Triplet.Cluster.Marker.marked_bound
#check Triplet.Cluster.Marker.control_growth
#print axioms Triplet.Cluster.Marker.control_growth
#check Triplet.Cluster.Marker.free_eq
#print axioms Triplet.Cluster.Marker.free_eq
#check Solution.order_zero
#print axioms Solution.order_zero
#check Solution.order_weak
#print axioms Solution.order_weak
#check Solution.order_positive_near
#print axioms Solution.order_positive_near
#check Solution.same_zero
#print axioms Solution.same_zero
#check Solution.right_limit
#print axioms Solution.right_limit
#check Solution.strict_jump
#print axioms Solution.strict_jump
#check Solution.peak_limit
#print axioms Solution.peak_limit
#check Solution.window_rate
#print axioms Solution.window_rate
#check Solution.all_windows
#print axioms Solution.all_windows
#check Solution.symmetric_vanishes
#print axioms Solution.symmetric_vanishes
#check Solution.weak_phase
#print axioms Solution.weak_phase
#check Isolated.reduce_zero
#print axioms Isolated.reduce_zero
#check Isolated.detection
#print axioms Isolated.detection
#check XY.Square.Dots.Atlas.Singlet.credit
#print axioms XY.Square.Dots.Atlas.Singlet.credit
#check XY.Square.Dots.Atlas.Invoice.detects
#print axioms XY.Square.Dots.Atlas.Invoice.detects
#check Isolated.order_of_detection
#print axioms Isolated.order_of_detection
#check Weak.signed_penalty
#print axioms Weak.signed_penalty
#check Weak.actual
#print axioms Weak.actual
#check Weak.signed_windows
#print axioms Weak.signed_windows
#check Weak.right_uniform
#print axioms Weak.right_uniform
#check Weak.small_positive
#print axioms Weak.small_positive
#check Triplet.Cluster.Marker.stable
#print axioms Triplet.Cluster.Marker.stable
#check Triplet.Cluster.Stamp.covered
#print axioms Triplet.Cluster.Stamp.covered
#check Solution.energy
#print axioms Solution.energy
#check Solution.strong_phase
#print axioms Solution.strong_phase
#check Solution.uniform_margin
#print axioms Solution.uniform_margin
#check Reach.third_zero
#print axioms Reach.third_zero
#check Reach.accepted
#print axioms Reach.accepted
#check Reach.inner_band
#print axioms Reach.inner_band
#check Reach.middle_band
#print axioms Reach.middle_band
#check Reach.outer_band
#print axioms Reach.outer_band
#check Field.sampled
#print axioms Field.sampled
#check Field.benefit
#print axioms Field.benefit
#check Field.reject
#print axioms Field.reject
#check Field.rung_down
#print axioms Field.rung_down
#check Field.lower
#print axioms Field.lower
#check Field.inner_band
#print axioms Field.inner_band
#check Field.middle_band
#print axioms Field.middle_band
#check Field.outer_band
#print axioms Field.outer_band
#check Field.band_ordered
#print axioms Field.band_ordered
#check Triplet.Cluster.Marker.odd_star
#print axioms Triplet.Cluster.Marker.odd_star
#check Triplet.Cluster.Marker.triple_support
#print axioms Triplet.Cluster.Marker.triple_support
#check Triplet.Cluster.Marker.contact_projected
#print axioms Triplet.Cluster.Marker.contact_projected
#check Triplet.Cluster.Marker.sparse_exclusion
#print axioms Triplet.Cluster.Marker.sparse_exclusion
#check Triplet.Cluster.Stamp.Face.four
#print axioms Triplet.Cluster.Stamp.Face.four
#check Triplet.Cluster.Stamp.Wind.pos5
#print axioms Triplet.Cluster.Stamp.Wind.pos5
#check Triplet.Cluster.Stamp.Wind.neg5
#print axioms Triplet.Cluster.Stamp.Wind.neg5
#check Triplet.Cluster.Stamp.Wind.good_pos
#print axioms Triplet.Cluster.Stamp.Wind.good_pos
#check Triplet.Cluster.Stamp.Wind.good_neg
#print axioms Triplet.Cluster.Stamp.Wind.good_neg
#check Triplet.Cluster.Stamp.Wind.contact_lower
#print axioms Triplet.Cluster.Stamp.Wind.contact_lower
#check Triplet.gap_stamp
#print axioms Triplet.gap_stamp
#check Triplet.gap_stamp_sharp
#print axioms Triplet.gap_stamp_sharp
#check Twelve.inner_band
#print axioms Twelve.inner_band
#check Twelve.middle_band
#print axioms Twelve.middle_band
#check Twelve.outer_band
#print axioms Twelve.outer_band
#check Twelve.band_ordered
#print axioms Twelve.band_ordered
#check Solution.ladder_energy
#print axioms Solution.ladder_energy
#check Solution.middle_transport
#print axioms Solution.middle_transport
#check Block.Twelve.Slab.positive
#print axioms Block.Twelve.Slab.positive
#check Block.Twelve.Flat.positive
#print axioms Block.Twelve.Flat.positive
#check Block.Twelve.certified
#print axioms Block.Twelve.certified
#check SquareBand.Input.Rails.line
#print axioms SquareBand.Input.Rails.line
#check SquareBand.Input.Spur.line
#print axioms SquareBand.Input.Spur.line
#check Quintic.ladder_interval
#print axioms Quintic.ladder_interval
#check Twelve.block25
#print axioms Twelve.block25
#check Twelve.block26
#print axioms Twelve.block26
#check Twelve.block27
#print axioms Twelve.block27
#check Twelve.block29
#print axioms Twelve.block29
#check Twelve.block33
#print axioms Twelve.block33
#check Twelve.block38
#print axioms Twelve.block38
#check Twelve.FlatW51.holds
#print axioms Twelve.FlatW51.holds
#check Twelve.block1661
#print axioms Twelve.block1661
#check Twelve.block1766
#print axioms Twelve.block1766
#check Twelve.block1786
#print axioms Twelve.block1786
#check Twelve.block1798
#print axioms Twelve.block1798
#check Flips.outer_band
#print axioms Flips.outer_band
#check Flips.middle_band
#print axioms Flips.middle_band
#check Flips.band_ordered
#print axioms Flips.band_ordered
#check Flips.block24
#print axioms Flips.block24
#check Flips.block1775
#print axioms Flips.block1775
#check Flips.block1800
#print axioms Flips.block1800
#check Flips.split24
#print axioms Flips.split24
#check Quintic.Quint.holds
#print axioms Quintic.Quint.holds
#check Quintic.splitField
#print axioms Quintic.splitField
#check Dynamic.Flips.controlled
#print axioms Dynamic.Flips.controlled
#check Dynamic.Flips.crossed
#print axioms Dynamic.Flips.crossed
#check Dynamic.Flips.add_sums
#print axioms Dynamic.Flips.add_sums
#check Triplet.gap_seventh
#print axioms Triplet.gap_seventh
#check Triplet.Cluster.Stamp.Long.good_pos
#print axioms Triplet.Cluster.Stamp.Long.good_pos
#check Triplet.Cluster.Stamp.Long.good_neg
#print axioms Triplet.Cluster.Stamp.Long.good_neg
#check Triplet.Cluster.Stamp.Long.lower
#print axioms Triplet.Cluster.Stamp.Long.lower
#check Triplet.Cluster.Stamp.FourBox.four
#print axioms Triplet.Cluster.Stamp.FourBox.four
#check Triplet.Cluster.Diagram.Slices.Wide7.recovered
#print axioms Triplet.Cluster.Diagram.Slices.Wide7.recovered
#check Triplet.Cluster.Diagram.Slices.Wide7.steps
#print axioms Triplet.Cluster.Diagram.Slices.Wide7.steps
#check Triplet.Cluster.Diagram.Slices.Wide7.funded
#print axioms Triplet.Cluster.Diagram.Slices.Wide7.funded
#check Triplet.Cluster.Marker.square_projected
#print axioms Triplet.Cluster.Marker.square_projected
#check Triad.SlabW1801.holds
#print axioms Triad.SlabW1801.holds
#check Triad.SlabW1814.holds
#print axioms Triad.SlabW1814.holds
#check Triad.SlabW1821.holds
#print axioms Triad.SlabW1821.holds
#check Triad.SlabW1830.holds
#print axioms Triad.SlabW1830.holds
#check Triad.section281
#print axioms Triad.section281
#check Triad.section324
#print axioms Triad.section324
#check Triad.middle_band
#print axioms Triad.middle_band
#check Triad.outer_band
#print axioms Triad.outer_band
#check Triad.inner_band
#print axioms Triad.inner_band
#check Quintic.sector_interval
#print axioms Quintic.sector_interval
#check Dynamic.Triad.joined_val
#print axioms Dynamic.Triad.joined_val
#check Dynamic.Triad.add_compressed
#print axioms Dynamic.Triad.add_compressed

example {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      52347142/10^8 + g*(23074212/10^8) < Order.binding u :=
  Solution.ridge_energy hg

example {g J : ℝ} (hg : 49752/10000 ≤ g) (hJ : 0 < J) :
    J*(g-939/200) ≤ E₁ J g 1 - E₀ J g 1 := Solution.side_four hg hJ

#check Solution.side_four
#print axioms Solution.side_four
#check Solution.ridge_energy
#print axioms Solution.ridge_energy
#check Triplet.Cluster.Stamp.TinyBox.four
#print axioms Triplet.Cluster.Stamp.TinyBox.four
#check Pole.even_wall
#print axioms Pole.even_wall
#check Pole.spectral_wall
#print axioms Pole.spectral_wall
#check Pole.signed_pole
#print axioms Pole.signed_pole
#check Pole.signed_even
#print axioms Pole.signed_even
#check Pole.gram_kernel
#print axioms Pole.gram_kernel
#check Triad.wide_outer
#print axioms Triad.wide_outer
#check Triad.wide_middle
#print axioms Triad.wide_middle
#check Triad.wide_ordered
#print axioms Triad.wide_ordered
#check Quintic.Fast.sector_interval
#print axioms Quintic.Fast.sector_interval
#check SquareBand.Input.Ridge.line
#print axioms SquareBand.Input.Ridge.line

#check Triplet.Cluster.Stamp.Pocket.four
#print axioms Triplet.Cluster.Stamp.Pocket.four
#check Pole.spectral_rule
#print axioms Pole.spectral_rule
#check Pole.normalized
#print axioms Pole.normalized
#check Pole.bulk
#print axioms Pole.bulk
#check Pole.face_even
#print axioms Pole.face_even
#check Pole.face_pole
#print axioms Pole.face_pole
#check Pole.odd_average
#print axioms Pole.odd_average
#check Pole.orbit_odd
#print axioms Pole.orbit_odd
#check Pole.localPrice_eq
#print axioms Pole.localPrice_eq
#check Pole.fromPrices
#print axioms Pole.fromPrices
#check Pole.integer_bound
#print axioms Pole.integer_bound
#check Pole.angular_bound
#print axioms Pole.angular_bound
#check Pole.tile_weight
#print axioms Pole.tile_weight
#check Pole.symmetrize
#print axioms Pole.symmetrize

#check Triad.ridge_outer
#print axioms Triad.ridge_outer
#check Triad.ridge_middle
#print axioms Triad.ridge_middle
#check Triad.ridge_ordered
#print axioms Triad.ridge_ordered
#check Triad.up_inner
#print axioms Triad.up_inner
#check Dynamic.Six.product_val
#print axioms Dynamic.Six.product_val
#check Dynamic.Six.gram_nonneg
#print axioms Dynamic.Six.gram_nonneg
#check Dynamic.Six.around_four_at
#print axioms Dynamic.Six.around_four_at
#check Dynamic.Six.displaced_bound
#print axioms Dynamic.Six.displaced_bound
#check Dynamic.Six.joint_nonneg
#print axioms Dynamic.Six.joint_nonneg
#check Dynamic.Six.data_five
#print axioms Dynamic.Six.data_five
#check Dynamic.Six.cost_avg
#print axioms Dynamic.Six.cost_avg
#check Dynamic.Six.energy_stars
#print axioms Dynamic.Six.energy_stars
#check Dynamic.Six.switch_eq
#print axioms Dynamic.Six.switch_eq
#check Dynamic.Six.network_val
#print axioms Dynamic.Six.network_val
#check Dynamic.Six.energy_total
#print axioms Dynamic.Six.energy_total
#check Dynamic.Six.stationary
#print axioms Dynamic.Six.stationary
#check Dynamic.Six.energy_pos
#print axioms Dynamic.Six.energy_pos
#check Dynamic.Six.around_five_at
#print axioms Dynamic.Six.around_five_at
#check Dynamic.Six.around_five_flip
#print axioms Dynamic.Six.around_five_flip

#check Triplet.gap_paired
#print axioms Triplet.gap_paired
#check Remesh.moments_three
#print axioms Remesh.moments_three
#check Remesh.valid_three
#print axioms Remesh.valid_three
#check Remesh.room
#print axioms Remesh.room
#check Remesh.replace_sound
#print axioms Remesh.replace_sound
#check Remesh.transfer
#print axioms Remesh.transfer
#check Remesh.within
#print axioms Remesh.within
#check Remesh.exterior
#print axioms Remesh.exterior
#check Remesh.bill_interp
#print axioms Remesh.bill_interp
#check Remesh.all_sizes
#print axioms Remesh.all_sizes
#check Remesh.singlet
#print axioms Remesh.singlet
#check Remesh.singlet_grid
#print axioms Remesh.singlet_grid
#check Remesh.grid_margin
#print axioms Remesh.grid_margin
#check Layer.gate_le
#print axioms Layer.gate_le
#check Layer.step_bound
#print axioms Layer.step_bound
#check Layer.packed
#print axioms Layer.packed
#check Layer.data_le
#print axioms Layer.data_le
#check Layer.eligible
#print axioms Layer.eligible
#check Layer.branch_coordinates
#print axioms Layer.branch_coordinates
#check Layer.layer_factor
#print axioms Layer.layer_factor
#check Layer.grid_odd
#print axioms Layer.grid_odd
#check Layer.average_inverse
#print axioms Layer.average_inverse
#check Layer.sheet_exists
#print axioms Layer.sheet_exists
#check Layer.populate_area
#print axioms Layer.populate_area
#check Layer.off_charge
#print axioms Layer.off_charge
#check Layer.invoice
#print axioms Layer.invoice
#check Layer.cov_eq
#print axioms Layer.cov_eq
#check Layer.observe_sym
#print axioms Layer.observe_sym
#check Layer.observe_mono
#print axioms Layer.observe_mono
#check Layer.branch_mean
#print axioms Layer.branch_mean
#check Layer.mean_grid
#print axioms Layer.mean_grid
#check Layer.charge_eq
#print axioms Layer.charge_eq
#check Layer.charge_even
#print axioms Layer.charge_even
#check Layer.stripe_wave
#print axioms Layer.stripe_wave
#check Layer.row_observe
#print axioms Layer.row_observe
#check Layer.row_even
#print axioms Layer.row_even
#check Layer.row_ray
#print axioms Layer.row_ray
#check Layer.row_channel
#print axioms Layer.row_channel
#check Layer.credit_nonneg
#print axioms Layer.credit_nonneg
#check Layer.backs
#print axioms Layer.backs
#check Layer.paid
#print axioms Layer.paid
#check Layer.atom_eq
#print axioms Layer.atom_eq
#check Layer.atom_le
#print axioms Layer.atom_le
#check Layer.charge_bound
#print axioms Layer.charge_bound
#check Layer.bulk
#print axioms Layer.bulk
#check Layer.bragg_of_bill
#print axioms Layer.bragg_of_bill
#check Dynamic.Six.chir_eq
#print axioms Dynamic.Six.chir_eq
#check Dynamic.Six.chir_slide
#print axioms Dynamic.Six.chir_slide
#check Dynamic.Six.chir_product
#print axioms Dynamic.Six.chir_product
#check Dynamic.Six.Reduce.three_val
#print axioms Dynamic.Six.Reduce.three_val
#check Dynamic.Six.Reduce.mid_flip
#print axioms Dynamic.Six.Reduce.mid_flip
#check Dynamic.Six.Reduce.volume_val
#print axioms Dynamic.Six.Reduce.volume_val
#check Dynamic.Six.Reduce.four_val
#print axioms Dynamic.Six.Reduce.four_val
#check Dynamic.Six.Reduce.crossed_val
#print axioms Dynamic.Six.Reduce.crossed_val
#check Dynamic.Six.Reduce.exchange_val
#print axioms Dynamic.Six.Reduce.exchange_val
#check Dynamic.Six.switch_row_val
#print axioms Dynamic.Six.switch_row_val
#check Dynamic.Six.exchange_row_val
#print axioms Dynamic.Six.exchange_row_val
#check Dynamic.Six.energy_row_val
#print axioms Dynamic.Six.energy_row_val
#check Dynamic.Six.energy_nonneg
#print axioms Dynamic.Six.energy_nonneg
#check Dynamic.Six.energy_stationary
#print axioms Dynamic.Six.energy_stationary
#check Dynamic.Six.row5_val
#print axioms Dynamic.Six.row5_val
#check Triad.section228
#print axioms Triad.section228
#check Triad.block23
#print axioms Triad.block23
#check Triad.weak_outer
#print axioms Triad.weak_outer
#check Triad.section2475
#print axioms Triad.section2475
#check Triad.block25
#print axioms Triad.block25
#check Triad.block27
#print axioms Triad.block27
#check Triad.weak_middle
#print axioms Triad.weak_middle
#check Triad.wings_outer
#print axioms Triad.wings_outer
#check Triad.wings_middle
#print axioms Triad.wings_middle
#check Triad.wings_ordered
#print axioms Triad.wings_ordered
#check Triad.block1790
#print axioms Triad.block1790
#check Triad.section18184
#print axioms Triad.section18184
#check Triad.ridge_inner
#print axioms Triad.ridge_inner
#check Triplet.Cluster.Stamp.Contour.Forward.Proofs.routed
#print axioms Triplet.Cluster.Stamp.Contour.Forward.Proofs.routed
#check Triplet.Cluster.Stamp.Contour.Forward.score
#print axioms Triplet.Cluster.Stamp.Contour.Forward.score
#check Triplet.Cluster.Stamp.Contour.Forward.complete
#print axioms Triplet.Cluster.Stamp.Contour.Forward.complete
#check Triplet.Cluster.Stamp.Contour.lower
#print axioms Triplet.Cluster.Stamp.Contour.lower
#check Triplet.Cluster.Stamp.Paired.Forward.Proofs.routed
#print axioms Triplet.Cluster.Stamp.Paired.Forward.Proofs.routed
#check Triplet.Cluster.Stamp.Paired.Forward.complete
#print axioms Triplet.Cluster.Stamp.Paired.Forward.complete
#check Triplet.Cluster.Stamp.Paired.good_pos
#print axioms Triplet.Cluster.Stamp.Paired.good_pos
#check Triplet.Cluster.Stamp.Paired.good_neg
#print axioms Triplet.Cluster.Stamp.Paired.good_neg
#check Triplet.Cluster.Stamp.for_positive_paired
#print axioms Triplet.Cluster.Stamp.for_positive_paired
#check Triplet.Cluster.Stamp.LevelFive.Forward.Proofs.routed
#print axioms Triplet.Cluster.Stamp.LevelFive.Forward.Proofs.routed
#check Triplet.Cluster.Stamp.LevelFive.Forward.complete
#print axioms Triplet.Cluster.Stamp.LevelFive.Forward.complete
#check Triplet.Cluster.Stamp.LevelFive.good_pos
#print axioms Triplet.Cluster.Stamp.LevelFive.good_pos
#check Triplet.Cluster.Stamp.LevelFive.good_neg
#print axioms Triplet.Cluster.Stamp.LevelFive.good_neg

#check Triad.block29
#print axioms Triad.block29
#check Triad.block32
#print axioms Triad.block32
#check Triad.lower_inner
#print axioms Triad.lower_inner

#check Dynamic.Six.sparse5_val
#print axioms Dynamic.Six.sparse5_val
#check Dynamic.Six.upper_val
#print axioms Dynamic.Six.upper_val
#check Dynamic.Six.origin_five
#print axioms Dynamic.Six.origin_five
#check Layer.form_val
#print axioms Layer.form_val
#check Layer.bragg_of_form
#print axioms Layer.bragg_of_form
#check Layer.compressed_val
#print axioms Layer.compressed_val
#check Layer.bragg_compressed
#print axioms Layer.bragg_compressed
#check Triplet.Cluster.Diagram.Slices.LevelFive.rest
#print axioms Triplet.Cluster.Diagram.Slices.LevelFive.rest
#check Triplet.Cluster.Stamp.LevelFive.lower
#print axioms Triplet.Cluster.Stamp.LevelFive.lower
#check Triplet.Cluster.Stamp.Contour.good_pos
#print axioms Triplet.Cluster.Stamp.Contour.good_pos
#check Triplet.Cluster.Stamp.Contour.good_neg
#print axioms Triplet.Cluster.Stamp.Contour.good_neg
#check Triplet.gap_contour
#print axioms Triplet.gap_contour

#check Dynamic.Six.orbit5_val
#print axioms Dynamic.Six.orbit5_val
#check Layer.reduced_val
#print axioms Layer.reduced_val
#check Layer.bragg_reduced
#print axioms Layer.bragg_reduced
#check Dynamic.Six.summarized_five
#print axioms Dynamic.Six.summarized_five
#check Dynamic.Six.outer_val
#print axioms Dynamic.Six.outer_val
#check Triad.section2792
#print axioms Triad.section2792
#check Triad.block30
#print axioms Triad.block30
#check Triad.weak_inner
#print axioms Triad.weak_inner

#check Triplet.gap_at_five
#print axioms Triplet.gap_at_five
#check Dynamic.Six.Identifies.five
#print axioms Dynamic.Six.Identifies.five
#check Triplet.Cluster.Interior.Side.frozen_enclosed
#print axioms Triplet.Cluster.Interior.Side.frozen_enclosed

#check Solution.order_positive_line
#print axioms Solution.order_positive_line
#check Solution.order_small
#print axioms Solution.order_small
#check Solution.order_small_middle
#print axioms Solution.order_small_middle
#check Solution.order_small_inner
#print axioms Solution.order_small_inner
#check Solution.gapless_small
#print axioms Solution.gapless_small
#check Solution.weak_explicit
#print axioms Solution.weak_explicit
#check XY.Square.Layers.Sheet.total_change
#print axioms XY.Square.Layers.Sheet.total_change
#check XY.Square.Layers.Sheet.bill_floor
#print axioms XY.Square.Layers.Sheet.bill_floor
#check XY.Square.Layers.Sheet.profile_loss
#print axioms XY.Square.Layers.Sheet.profile_loss
#check Triad.plateau_outer
#print axioms Triad.plateau_outer
#check Triad.taper_middle
#print axioms Triad.taper_middle
#check Triad.taper_inner
#print axioms Triad.taper_inner
#check Triplet.Cluster.Stamp.InnerFour.four
#print axioms Triplet.Cluster.Stamp.InnerFour.four

#check Triad.narrow_outer
#print axioms Triad.narrow_outer
#check Triad.narrow_ordered
#print axioms Triad.narrow_ordered
#check Triad.narrow_middle
#print axioms Triad.narrow_middle
#check Triad.narrow_inner
#print axioms Triad.narrow_inner
#check Quintic.Oriented.right_interval
#print axioms Quintic.Oriented.right_interval

#check Triplet.Cluster.Diagram.Slices.Below.bottom_marks
#print axioms Triplet.Cluster.Diagram.Slices.Below.bottom_marks
#check Triplet.Cluster.Diagram.Slices.Below.local_ordinary
#print axioms Triplet.Cluster.Diagram.Slices.Below.local_ordinary
#check Triplet.Cluster.Diagram.Slices.Below.traces_ordinary
#print axioms Triplet.Cluster.Diagram.Slices.Below.traces_ordinary
#check Triplet.Cluster.Diagram.Slices.Below.rest9
#print axioms Triplet.Cluster.Diagram.Slices.Below.rest9
#check Triplet.Cluster.Stamp.Contact.Large.forward_paid
#print axioms Triplet.Cluster.Stamp.Contact.Large.forward_paid
#check Triplet.Cluster.Stamp.Contact.Large.reverse_paid
#print axioms Triplet.Cluster.Stamp.Contact.Large.reverse_paid
#check Triplet.Cluster.Stamp.Below.lower
#print axioms Triplet.Cluster.Stamp.Below.lower
#check Triplet.Cluster.Stamp.for_positive_below
#print axioms Triplet.Cluster.Stamp.for_positive_below
#check Triplet.gap_below
#print axioms Triplet.gap_below
#check Solution.uniform_margin_below
#print axioms Solution.uniform_margin_below

#check XY.Square.Layers.Both.interval
#print axioms XY.Square.Layers.Both.interval
#check Solution.order_interval
#print axioms Solution.order_interval
#check Solution.ordered_interval
#print axioms Solution.ordered_interval
#check Solution.transport_interval
#print axioms Solution.transport_interval
#check Solution.gapless_interval
#print axioms Solution.gapless_interval
#check Solution.certified
#print axioms Solution.certified

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let ourNamespace := fun (n : Name) =>
    (`Bilayer).isPrefixOf n || (`SquareBand).isPrefixOf n ||
    (`XY).isPrefixOf n || (`XXZ).isPrefixOf n
  -- Include declarations made in a different namespace by any project file.
  let modules := env.header.moduleNames.map fun n =>
    ourNamespace n || n == `Spec || n == `Solution
  let moduleCount := (modules.filter id).size
  let mut count : Nat := 0
  for (name, _info) in env.constants do
    let ours := (env.getModuleIdxFor? name).any fun i => modules[i.toNat]?.getD false
    unless ours || ourNamespace name do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if count == 0 then throwError "No bilayer declarations loaded"
  logInfo m!"Checked {count} declarations from {moduleCount} project modules and project namespaces against the axiom allowlist"
