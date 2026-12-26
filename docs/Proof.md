# Mathematical Proof Guide

This guide maps the mathematical structure of the proof across the Lean 4
modules in [`Bilayer/`](../Bilayer/) and [`Single/`](../Single/).

## 1. Finite-volume structure and bulk limits

* **Bipartite representation and physical bonds.**
  [`Bilayer/Model.lean`](../Bilayer/Model.lean) formulates a general weighted
  five-bond bipartite swap Hamiltonian on finite quotients `Period`.
  [`Bilayer/Geometry.lean`](../Bilayer/Geometry.lean) specializes this to the
  even periodic bilayer torus `box n g` of side $L = 2(n+1)$ and the primitive
  single-layer quotient `plane n`, encoding the checkerboard color
  $`b = (r_1 + r_2 \bmod 2) \oplus \ell`$ via `layerSite` and `physical_sign`.
  [`Bilayer/Bonds.lean`](../Bilayer/Bonds.lean) identifies the oriented swap
  sum with the physical undirected in-plane and rung bonds (`box_bonds`,
  `edge_unique`, `side_two`).
* **Marshall sign, singlet uniqueness, and decoupling at $g = 0$.**
  [`Bilayer/Weighted.lean`](../Bilayer/Weighted.lean) and
  [`Bilayer/Singlet.lean`](../Bilayer/Singlet.lean) adapt the Marshall–Lieb–Mattis
  sign argument to five nonnegative bond weights, proving uniqueness up to phase
  and total spin $S = 0$ singlet character whenever the first three directions are
  active ($g > 0$, or `plane n`).
  [`Bilayer/Decouple.lean`](../Bilayer/Decouple.lean) and
  [`Bilayer/Selection.lean`](../Bilayer/Selection.lean) decompose `box n 0` into
  two disjoint copies of `plane n` and prove via a nonnegative energy-loss
  functional (`splitLoss`) that the unique ground state at $g = 0$ is the tensor
  product `tensor v v` (`zero_product`, `box_singlet`, `box_unique`,
  `box_translate`).
* **Compactness and Følner convergence.**
  [`Bilayer/Bulk.lean`](../Bilayer/Bulk.lean) uses Tychonoff compactness on
  local Pauli words (`bulk_subseq`) to construct `Bulk g ω` accumulation points
  and proves translation invariance (`corr_shift`) and Følner convergence of
  staggered window moments to `bragg ω` (`bragg_tendsto`, `square_bragg`).

## 2. Reflection positivity and optical spin transport

* **Reflection positivity and finite-volume Gaussian domination.**
  [`Bilayer/Reflection.lean`](../Bilayer/Reflection.lean),
  [`Bilayer/Folding.lean`](../Bilayer/Folding.lean),
  [`Bilayer/Gauge.lean`](../Bilayer/Gauge.lean),
  [`Bilayer/Arc.lean`](../Bilayer/Arc.lean),
  [`Bilayer/Walls.lean`](../Bilayer/Walls.lean), and
  [`Bilayer/Gaussian.lean`](../Bilayer/Gaussian.lean) implement reflection
  positivity across all three lattice reflection directions (two in-plane
  bisecting directions and the interlayer plane) and derive the finite-volume
  Gaussian domination inequality `RP.gaussian` for every $g \ge 0$ and every
  box $L = 2(n+1)$.
* **Existence and uniqueness of the optical Drude weight.**
  [`Bilayer/Series.lean`](../Bilayer/Series.lean),
  [`Bilayer/Operators.lean`](../Bilayer/Operators.lean),
  [`Bilayer/Patch.lean`](../Bilayer/Patch.lean),
  [`Bilayer/Kernel.lean`](../Bilayer/Kernel.lean),
  [`Bilayer/Probe.lean`](../Bilayer/Probe.lean),
  [`Bilayer/Measures.lean`](../Bilayer/Measures.lean),
  [`Bilayer/Excitation.lean`](../Bilayer/Excitation.lean), and
  [`Bilayer/Optics.lean`](../Bilayer/Optics.lean) prove exact commutator growth
  bounds for the windowed total-rung $S^z$ density, establish convergence of all
  even spectral moments through the four-stage limit
  ($L \to \infty$, then $m \to \infty$, then $p \downarrow 0$, then
  $\nu \downarrow 0$), and obtain the unique Herglotz–Stieltjes spectral
  representation `optical_exists` and uniqueness `Optical.unique`.
* **Universal lower bound $D_a / J \ge 4 b_X^2$.**
  [`Bilayer/Channels.lean`](../Bilayer/Channels.lean),
  [`Bilayer/FiniteBound.lean`](../Bilayer/FiniteBound.lean), and
  [`Bilayer/OpticalLower.lean`](../Bilayer/OpticalLower.lean) apply positive-frequency
  Gaussian domination to quadrature cosine/sine $S^z$ probes paired with a
  far-field staggered witness, taking the limits in the exact order of
  [`Spec.lean`](../Spec.lean) to obtain $D_a / J \ge 4 b_X(\omega)^2$ along
  both axes for every $g \ge 0$ and every $\omega \in \mathrm{Bulk}(g)$
  (`Response.all_axes`).
* **Gap–order and gap–Drude dichotomies.**
  [`Bilayer/Levels.lean`](../Bilayer/Levels.lean),
  [`Bilayer/OpticalGap.lean`](../Bilayer/OpticalGap.lean),
  [`Bilayer/SpinGap.lean`](../Bilayer/SpinGap.lean), and
  [`Bilayer/Phases.lean`](../Bilayer/Phases.lean) prove that any
  volume-uniform spectral gap $\delta > 0$ forces both $b_X(\omega) = 0$
  (`UniformGap.bragg_zero`, via the transverse-mode Dirichlet sum rule) and
  $D_\alpha = 0$ (`UniformGap.optical_zero`), and conversely that $b_X(\omega) > 0$
  forces $E_1 - E_0 \to 0$ (`Approaches.gapless`, `gapless_of_mem`).

## 3. Window resolution and the zero-coupling jump

* **Window resolution and vanishing of the layer-symmetric channel.**
  [`Bilayer/Resolution/`](../Bilayer/Resolution/) applies the infrared upper
  bound to both the antisymmetric staggered mode `(k, false)` and the
  layer-symmetric staggered mode `evenMode k = (k + corner n, true)`.
  Because the dispersion $\lambda_g(p) = 4 - 4\zeta_p + g(1 - s_p)$ has a mass
  gap $2g$ at the layer-symmetric staggered wavevector whenever $g > 0$,
  [`Bilayer/Resolution/Vanish.lean`](../Bilayer/Resolution/Vanish.lean) proves
  that the symmetric-channel window average vanishes as $N, \lvert D_k \rvert \to \infty$
  (`symmetric_vanishes`), while
  [`Bilayer/Resolution/Limit.lean`](../Bilayer/Resolution/Limit.lean) proves
  convergence of the finite-box peak to $b_X(\omega)$ (`peak_limit`), the
  quantitative rate $5(1+g)/M$ for arbitrary windows of size at least $M^2$
  (`window_rate`), and convergence along all diverging window sequences
  (`all_windows`).
* **Single-layer order transfer and exact doubling at $g \downarrow 0$.**
  [`Single/`](../Single/) provides the isotropic single-layer square-lattice
  ground-state Néel order theorem (`XXZ.Atlas.Credit`, `XXZ.AtlasEnergy`).
  [`Bilayer/Isolated/`](../Bilayer/Isolated/) translates the single-layer
  occupation basis into the decoupled bilayer product state at $g = 0$, proving
  $b_X(0) \ge 27 / 20000$ (`order_zero`) and uniqueness of $b_X(0)$ across all
  bulk accumulation points (`same_zero`).
  [`Bilayer/Weak/`](../Bilayer/Weak/) bounds the total staggered spin intensity
  of both layers via the single-layer ground-state minimizer penalty as
  $g \downarrow 0$; combining this with `symmetric_vanishes` proves that the
  entire symmetric-channel weight transfers into the antisymmetric Néel channel
  for any $g > 0$, establishing $\lim_{g \downarrow 0} b_X(\omega_g) = 2 b_X(0)$
  unconditionally for every selection of bulk states (`right_limit`,
  `strict_jump`, `order_positive_near`, `weak_phase`).

## 4. Connected ordered interval $0 \le g \le 1.8524$

The continuous real interval $[0, 1.8524]$ is covered by two overlapping
finite-volume mechanisms that do not assume continuity of $b_X(g)$:

1. **Weak-coupling bridge ($0 \le g \le 0.022$).**
   [`Bilayer/Remesh/`](../Bilayer/Remesh/) and
   [`Bilayer/Layer/`](../Bilayer/Layer/) lift the single-layer frequency-moment
   criterion to arbitrary large even bilayer tori, reducing a fifth-order
   operator sum to local correlations (`Bilayer/Six/`).
   [`Bilayer/Reduction/`](../Bilayer/Reduction/) first proves the explicit
   affine positive-coupling bound $b_X \ge 0.002723 - 27.813 g$
   (`order_positive_line`) and the small-coupling intervals up to $g \le 0.0000979$.
   [`Bilayer/Duplex/`](../Bilayer/Duplex/) and
   [`Bilayer/Iris/`](../Bilayer/Iris/) then expand the iterated commutators in
   powers of $g$ (degrees $0$ through $5$) for a single ground vector on a large
   box, certifying two endpoint integer tables (`Iris/Start`, `Iris/End`,
   `Iris/Left`, `Iris/Right`, `Iris/Mix`) whose convex combination proves
   $b_X(\omega) \ge 1 / 20000$ uniformly for all $0 \le g \le 0.022$
   ([`Bilayer/Iris/Close.lean`](../Bilayer/Iris/Close.lean)).
2. **Infrared frequency-moment certificates ($0.021948 \le g \le 1.8524$).**
   The two regimes overlap on $[0.021948, 0.022]$. On the main interval,
   [`Bilayer/Order/`](../Bilayer/Order/) derives the finite-volume infrared
   inequality
   $2 \lambda_g(p) S_u(p)^2 \le (4 + 4\zeta_p) c + g(1 + s_p) v$
   (`Order.infrared`) together with zeroth-, first-, and second-moment
   identities and five-neighbor spin constraints (`Order.star`,
   `Order.Mixing.angular_explicit`).
   Higher-order variational ground-state energy lower bounds are certified by
   dressed-gate circuits (`Bilayer/Sweep/`), opposite-magnetization bilayer
   strip trials (`Bilayer/Field/`, proving `Solution.energy`), and interleaved
   bilayer transfer-matrix strip trials (`Bilayer/Ladder/`, proving
   `Solution.ridge_energy` and `Solution.ladder_energy`).
   Higher-order frequency moments (through fourth and fifth order), local
   positive-semidefinite Gram matrices on 8- to 12-spin blocks
   (`Bilayer/Gram/`, `Bilayer/Block/`, `Bilayer/Dynamic/`, `Bilayer/Fourth/`,
   `Bilayer/Quintic/`, `Bilayer/Wide/`, `Bilayer/Station/`, `Bilayer/Angular/`,
   `Bilayer/Reach/`, `Bilayer/Twelve/`, `Bilayer/Flips/`, `Bilayer/Pole/`),
   origin-sharing three-point inner products (`Bilayer/Triad/`), and signed
   one-sided quintic cone interpolations (`Bilayer/Taper/`) certify
   $b_X \ge 1 / 1000$ on $[0.027735, 1.8184]$, $b_X \ge 1 / 2500$ on
   $[0.024266, 1.8398]$, and $b_X \ge 1 / 20000$ on $[0.021948, 1.8524]$
   ([`Bilayer/Taper/Head.lean`](../Bilayer/Taper/Head.lean),
   [`Bilayer/Taper/Narrow.lean`](../Bilayer/Taper/Narrow.lean)).

## 5. Strong-coupling uniform spectral gap ($g \ge 4.9752$) and phase boundary

* **Bell transform and hard-core triplet creation algebra.**
  [`Bilayer/Triplet/`](../Bilayer/Triplet/) transforms the full spin space on
  each rung into the four-state singlet/triplet Bell basis (`Bell.lean`,
  `Basis.lean`) and embeds amplitudes into the commutative algebra `Poly R` of
  hard-core triplet creation operators (`Creation.lean`), where the rung
  Hamiltonian acts diagonally as the triplet number operator (`Derivation.lean`).
  Using Marshall-sign positivity, [`Bilayer/Triplet/Path.lean`](../Bilayer/Triplet/Path.lean)
  proves that the vacuum (all-singlet) component of the true finite-volume
  ground state is nonzero for every $g > 0$ (`vacuum_nonzero`).
* **Ground-state continuation and dressed fluctuation operator.**
  [`Bilayer/Triplet/Continuity.lean`](../Bilayer/Triplet/Continuity.lean) and
  [`Bilayer/Triplet/Scaled.lean`](../Bilayer/Triplet/Scaled.lean) normalize the
  unique ground branch along $t = g^{-1} \in [0, T]$ at fixed torus size,
  apply a radial tilt `tilt z`, and conjugate the excitation Hamiltonian by the
  ground-state polynomial in `Poly R`. Confining the ground-state activity
  radius via the intermediate value theorem (`scaled_confine`) yields a direct
  $\ell^1$ column-sum criterion (`scaled_box_gap`) for a full-space
  `RayleighGap` uniform in volume.
* **Color symmetry and high-order signed cluster bounds.**
  Exploiting $S_3$ symmetry of the three triplet colors
  ([`Bilayer/Triplet/Uniform.lean`](../Bilayer/Triplet/Uniform.lean)),
  successive refinements lower the uniform threshold from the analytic
  contact bound $g \ge 6.61$ (`Bilayer/Triplet/Contact.lean`) through
  support-resolved color norms (`Cluster/`, `Diagram/`, `Tight/`, `Compact/`,
  `Weighted/`, `Spin/`, `Corner/`, `Paths/`, `Slices/`, `Counted/`, `Overlap/`,
  `Adjacent/`, `Marker/`, `Stamp/`, `Contact/`, `Seventh/`, `Nine/`, `Paired/`,
  `LevelFive/`, `Contour/`) down to the sharp ninth-order signed sum and
  two-step stride assembly in [`Bilayer/Below/`](../Bilayer/Below/) and
  [`Bilayer/Stride/`](../Bilayer/Stride/).
  Together with the dedicated $L = 2$ bound from $g \ge 4.7$ (`side_two`) and
  the dedicated $L = 4$ certificate (`Bilayer/Below/Four/Final.lean`,
  `side_four`), [`Bilayer/Below/Full.lean`](../Bilayer/Below/Full.lean) proves
  `UniformGap g (g - 939 / 200)` for all $g \ge 4.9752$ across every even box
  $L = 2(n+1) \ge 2$ (`Triplet.gap_below`).
* **Phase boundary.**
  Since $1.8524 \in \mathcal{O}$ (`ordered_interval`) and
  $4.9752 \notin \mathcal{O}$ (`no_order`), connectedness of the closed interval
  $[1.8524, 4.9752]$ yields at least one point $g_c \in [1.8524, 4.9752]$ in
  the topological frontier $\partial \mathcal{O}$
  ([`exists_boundary_of_mem`](../Bilayer/Phases.lean#L75),
  [`boundary`](../Solution.lean#L313)).
