# Rigorous Néel Order and Rung-Singlet Gap in the Bilayer Square-Lattice Spin-1/2 Heisenberg Model

[Specification](Spec.lean) · [Certified targets](Bilayer/VerifiedRange.lean) ·
[Proof entry point](Solution.lean) · [Axiom audit](Check.lean) ·
[Theorem index](docs/Theorems.md) · [Proof guide](docs/Proof.md) ·
[Verification record](docs/Verification.md) · [Sources](docs/Sources.md) ·
[Citation](CITATION.cff)

This Lean 4.36.0 / Mathlib v4.36.0 formalization accompanies the paper *Rigorous Néel Order and Rung-Singlet Gap in the Bilayer Square-Lattice Spin-1/2 Heisenberg Model*. It proves zero-temperature Néel long-range order, ballistic spin transport, vanishing finite-volume excitation gaps, an exact factor-of-two discontinuity in the Néel Bragg weight in the zero-coupling limit $g \downarrow 0$, a volume-uniform full-space spectral gap in the strong-coupling rung-singlet phase, and the existence of a phase boundary for the spin-1/2 antiferromagnetic Heisenberg model on the two-dimensional bilayer square lattice.

Without assuming continuity of the order parameter in the interlayer coupling
$g = J_\perp / J$, the proof entry point [`Solution.lean`](Solution.lean)
exposes **50 public theorems** in `Bilayer.Solution` and proves the certified
conjunction [`Bilayer.Target.Certified`](Bilayer/VerifiedRange.lean#L29)
([`Bilayer.Solution.certified`](Solution.lean#L341)):

* **Connected ordered, conducting, and gapless interval ($0 \le g \le 1.8524$).**
  For every real coupling $0 \le g \le 1.8524$ and every bulk accumulation point
  $\omega$ of the finite-volume ground states, the staggered Néel Bragg weight
  satisfies $b_X(\omega) \ge 1 / 20000$, the zero-temperature longitudinal spin
  Drude weight along both lattice axes satisfies
  $D_a / J \ge 4 b_X(\omega)^2 \ge 1 / 10^8$, and the finite-volume spectral gap
  vanishes ($E_1 - E_0 \to 0$) along the full sequence of even periodic boxes
  ([`order_interval`](Solution.lean#L320),
  [`transport_interval`](Solution.lean#L329),
  [`gapless_interval`](Solution.lean#L337)). Stronger nested floors hold on
  interior subintervals, including $b_X \ge 1 / 2500$ on
  $[0.024266, 1.8398]$ and $b_X \ge 1 / 1000$ on $[0.027735, 1.8184]$, as well
  as explicit small-coupling bounds near $g = 0$.
* **Exact factor-of-two jump at $g \downarrow 0$.** At $g = 0$ the unique
  finite-volume ground state is the tensor product of two single-layer singlets,
  every bulk accumulation point shares the same Bragg weight
  $b_X(0) \ge 27 / 20000$ ([`order_zero`](Solution.lean#L224),
  [`same_zero`](Solution.lean#L265)), and for **any** selection $g \mapsto \omega_g$
  of bulk accumulation points at $g > 0$ the right limit is exactly doubled:
  $\lim_{g \downarrow 0} b_X(\omega_g) = 2 b_X(0)$
  ([`right_limit`](Solution.lean#L268), [`strict_jump`](Solution.lean#L273)).
  This jump occurs because turning on any fixed $g > 0$ introduces a static
  infrared mass $2g$ in the layer-symmetric staggered channel, extinguishing its
  macroscopic Bragg weight ([`symmetric_vanishes`](Solution.lean#L293)); in the
  subsequent limit $g \downarrow 0$, the Néel Bragg weight doubles
  discontinuously along every selection of bulk states.
* **Universal optical Drude weight bound (all $g \ge 0$).** For every coupling
  $g \ge 0$, every bulk accumulation point $\omega$, and every in-plane
  direction $\alpha$, the longitudinal spin response admits a unique nonnegative
  Drude weight $D_\alpha / J$ with a finite positive regular spectral measure
  ([`optics`](Solution.lean#L87)), and along both coordinate axes
  $D_a / J \ge 4 b_X(\omega)^2$ holds unconditionally, including outside the
  certified ordered interval ([`optical_lower`](Solution.lean#L166),
  [`drude`](Solution.lean#L171)).
* **Uniform strong-coupling spectral gap and disordered phase ($g \ge 4.9752$).**
  For every $g \ge 4.9752$, every $J > 0$, and every even periodic box
  $L = 2(n + 1) \ge 2$, the full spin-space excitation spectrum obeys the
  volume-uniform gap $E_1 - E_0 \ge J (g - 939 / 200)$
  (giving $E_1 - E_0 \ge 1401 J / 5000$ for $g \ge 4.9752$ and
  $E_1 - E_0 \ge 61 J / 200$ for $g \ge 5$), while every bulk accumulation point
  satisfies $b_X(\omega) = 0$ and $D_\alpha = 0$ in all directions
  ([`strong_sharp`](Solution.lean#L113), [`strong_phase`](Solution.lean#L138),
  [`uniform_margin_below`](Solution.lean#L152)). At box side $L = 2$, the same
  linear bound $E_1 - E_0 \ge J (g - 939 / 200)$ already holds for all
  $g \ge 4.7$ ([`side_two`](Solution.lean#L92)).
* **Existence of a phase boundary.** The ordered coupling set
  $\mathcal{O} = \lbrace g \ge 0 : \forall \omega \in \mathrm{Bulk}(g),\; b_X(\omega) > 0 \rbrace$
  has at least one topological boundary point $g_c \in [1.8524, 4.9752]$
  ([`boundary`](Solution.lean#L313)).

The independent audit [`Check.lean`](Check.lean) checks all 50 public theorems
and every transitive dependency across all **10,923 project modules**
(**205,432 declarations**) against Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorry` placeholders and
zero `native_decide`.

```lean
import Solution

open Bilayer

example {g : ℝ} {ω : State} (hg : 0 ≤ g) (hr : g ≤ 1.8524) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω :=
  Solution.order_interval hg (by linarith) hω
```

## Model and limit conventions

On the even periodic square torus $\Lambda_n = (\mathbb{Z} / L \mathbb{Z})^2$
of side length $L = 2(n + 1)$ ($n \in \mathbb{N}$), there are $L^2$ vertical
rungs and $N = 2 L^2$ spin-1/2 sites $(r, \ell) \in \Lambda_n \times \lbrace 0, 1 \rbrace$
with physical spin operators $`\mathbf{S}_{r, \ell} = \boldsymbol{\sigma}_{r, \ell} / 2`$.
For $J > 0$ and $g \ge 0$, the physical Hamiltonian
([`Hamiltonian`](Spec.lean#L29), [`physical`](Bilayer/Model.lean#L74),
[`box`](Bilayer/Geometry.lean#L46)) is

$$
H_n(J, g)
  = J \sum_{\ell \in \lbrace 0, 1 \rbrace} \sum_{\langle r, r' \rangle}
      \mathbf{S}_{r, \ell} \cdot \mathbf{S}_{r', \ell}
    + g J \sum_{r \in \Lambda_n} \mathbf{S}_{r, 0} \cdot \mathbf{S}_{r, 1},
$$

where $`\mathbf{S}_i \cdot \mathbf{S}_j = \frac{1}{2} P_{ij}^{\mathrm{swap}} - \frac{1}{4} I`$.
Each undirected nearest-neighbor in-plane bond and each vertical rung is counted
exactly once: for $L \ge 4$ (`n > 0`), [`edge_unique`](Bilayer/Bonds.lean#L113)
verifies distinctness of the positive-direction edges; for $L = 2$ (`n = 0`),
the four directed shifts double-count the two undirected torus bonds, and
[`cost`](Bilayer/Geometry.lean#L41) halves the in-plane weights so that each
undirected bond retains unit weight ([`box_bonds`](Bilayer/Bonds.lean#L63),
[`side_two`](Bilayer/Bonds.lean#L136)).

Internally, [`Model.lean`](Bilayer/Model.lean) indexes each rung by its
checkerboard sublattice color $b = (r_1 + r_2 \bmod 2) \oplus \ell$, with
[`layerSite`](Bilayer/Geometry.lean#L97) and
[`physical_sign`](Bilayer/Geometry.lean#L112) identifying the physical layer
$\ell$ and the alternating sign $(-1)^{r_1 + r_2 + \ell}$. The basis states
diagonalize $\sigma^x$, while $\sigma^z$ toggles a single bit.

* **Finite-volume ground states and selection.** For every $g \ge 0$, $J > 0$,
  and $n \in \mathbb{N}$, $H_n(J, g)$ has a unique normalized ground vector up
  to global phase, which is an $SU(2)$ singlet in the full spin space and
  satisfies $E_0(J, g, n) < E_1(J, g, n)$ ([`finite`](Solution.lean#L78),
  [`box_singlet`](Bilayer/Selection.lean#L170),
  [`box_unique`](Bilayer/Selection.lean#L179)). At $g = 0$,
  [`zero_product`](Bilayer/Selection.lean#L138) identifies the unique ground
  state as the tensor product of two identical single-layer ground singlets.
  [`Selected`](Bilayer/Bulk.lean#L15) specifies canonical $S_{\mathrm{tot}}^z = 0$
  ground vectors (with the product form at $g = 0$), and
  [`selected_iff`](Bilayer/Bulk.lean#L20) proves this coincides with full
  spin-space minimality (`Ground`).
* **Bulk accumulation points and Néel Bragg weight.** Fixing $g \ge 0$,
  [`Bulk`](Bilayer/Bulk.lean#L39) denotes any pointwise limit $\omega$ of
  local Pauli-word expectation values along a diverging sequence of even boxes
  $L_k = 2(N_k + 1) \to \infty$ (existence is guaranteed by compactness in
  [`bulk_subseq`](Bilayer/Bulk.lean#L48)). For a finite nonempty rung window
  $F \subset \mathbb{Z}^2$, [`moment`](Bilayer/Model.lean#L109) evaluates the
  bulk limit of

$$
Q(F, \psi)
  = \left\langle \psi \middle|
      \left(\frac{1}{2 \lvert F \rvert}
        \sum_{r \in F} \sum_{\ell \in \lbrace 0, 1 \rbrace}
          (-1)^{r_1 + r_2 + \ell} S_{r, \ell}^x\right)^2
    \middle| \psi \right\rangle,
$$

  and the Bragg weight [`bragg`](Bilayer/Model.lean#L112) is
  $b_X(\omega) = \inf_{\emptyset \neq F \subset \mathbb{Z}^2} \mathrm{moment}(\omega, F)$,
  which agrees with the limit along every Følner sequence
  ([`bragg_tendsto`](Bilayer/Bulk.lean#L327)) and in fact along every sequence
  of windows with $\lvert D_k \rvert \to \infty$, with explicit rate
  $\mathrm{moment}(\omega, F) \le b_X(\omega) + 5(1 + g) / M$ whenever
  $\lvert F \rvert \ge M^2$ ([`window_rate`](Solution.lean#L283),
  [`all_windows`](Solution.lean#L288)). Moreover, along any sequence
  approaching $\omega$, the finite-volume $(\pi, \pi, \pi)$ structure-factor
  peak converges directly to $b_X(\omega)$ ([`peak_limit`](Solution.lean#L278)).
* **Optical spin Drude weight and order of limits.** Working in units of $J$,
  [`density`](Spec.lean#L57) forms the windowed total-rung $S^z$ density
  $\rho_m(\alpha, p) = \sum_{r \in [0, m]^2} e^{i p (\alpha \cdot r)} (S_{r, 0}^z + S_{r, 1}^z)$
  with identical phase on both layers, and [`response`](Spec.lean#L68) defines

$$
R_n(\alpha, \nu, p, m)
  = \frac{\nu^2}{2 (m + 1)^2 p^2}
    \Bigl(
      \mathrm{Re}\thinspace\langle \rho_m(\alpha, p), L (L^2 + \nu^2)^{-1} \rho_m(\alpha, p) \rangle
      + (p \mapsto -p)
    \Bigr),
$$

  where $L = (H_n - E_0) / J$ is [`excitation`](Spec.lean#L33). The limits are
  taken in the strict order: (1) thermodynamic limit along any sequence
  approaching $\omega$ at fixed $g, \alpha, \nu > 0, p > 0, m$
  ([`ProbeLimit`](Spec.lean#L73)), (2) window removal $m \to \infty$
  ([`PlaneLimit`](Spec.lean#L77)), (3) long-wavelength limit $p \downarrow 0$
  ([`LongLimit`](Spec.lean#L80)), and (4) static frequency limit
  $\nu \downarrow 0$ ([`Optical`](Spec.lean#L85)), with the spectral
  decomposition
  $f(\nu) = D + \int_{(0, \infty)} \frac{\nu^2}{\nu^2 + E^2}\, d\mu(E)$
  for a finite positive measure $\mu$ supported on $(0, \infty)$.
* **Full-space spectral gap.** [`UniformGap`](Spec.lean#L38) states the
  variational Rayleigh lower bound
  $\delta \lVert v \rVert^2 \le \langle v, L v \rangle$ for all $v \perp u$ in
  the full $2^{2 L^2}$-dimensional spin space across all $n \in \mathbb{N}$;
  [`levels_iff`](Bilayer/Levels.lean#L140) proves equivalence with
  $E_1(J, g, n) - E_0(J, g, n) \ge J \delta$ for all $n \in \mathbb{N}$.

## Summary of verified results

All 50 public theorems in [`Solution.lean`](Solution.lean) are catalogued with
full signatures and line links in [`docs/Theorems.md`](docs/Theorems.md).

| Regime / topic | Verified conclusion | Key declarations (`Bilayer.Solution`) |
| --- | --- | --- |
| Existence & finite-volume uniqueness | Canonical ground singlets unique up to phase with $E_0 < E_1$ for all $g \ge 0$, $J > 0$, $L = 2(n+1)$; bulk accumulation points exist and Følner limits equal $b_X(\omega)$. | [`existence`](Solution.lean#L76) · [`finite`](Solution.lean#L78) |
| Universal optical response & Drude lower bound | Unique $D_\alpha / J \ge 0$ with finite positive regular measure for every $g \ge 0$, $\omega \in \mathrm{Bulk}(g)$, and direction $\alpha$; along both axes $D_a / J \ge 4 b_X(\omega)^2$. | [`optics`](Solution.lean#L87) · [`optical_lower`](Solution.lean#L166) · [`drude`](Solution.lean#L171) |
| Connected ordered, conducting, and gapless interval | Across the full real interval $0 \le g \le 1.8524$: $b_X(\omega) \ge 1/20000$, $D_a / J \ge 4 b_X^2 \ge 1/10^8$, and $E_1 - E_0 \to 0$ along all even boxes. | [`order_interval`](Solution.lean#L320) · [`ordered_interval`](Solution.lean#L326) · [`transport_interval`](Solution.lean#L329) · [`gapless_interval`](Solution.lean#L337) · [`certified`](Solution.lean#L341) |
| Stronger interior order & transport floors | $b_X \ge 1/2500$ ($D_a/J \ge 1/1562500$) on $[0.024266, 1.8398]$; $b_X \ge 1/1000$ ($D_a/J \ge 1/250000$) on $[0.027735, 1.8184]$ (and $[1/4, 3/2]$, $[3/10, 3/2]$); $b_X \ge 1/20000$ on $[0.021948, 1.8524]$. | [`order`](Solution.lean#L173) · [`order_middle`](Solution.lean#L176) · [`order_extended`](Solution.lean#L182) · [`order_inner`](Solution.lean#L179) · [`middle_transport`](Solution.lean#L195) · [`inner_transport`](Solution.lean#L188) |
| Zero coupling and factor-of-two jump | $b_X(0) \ge 27/20000$ is independent of the accumulation point; for $g > 0$, $b_X \ge 0.002723 - 27.813 g$ (giving explicit small-coupling floors up to $g \le 0.0000979$); as $g \downarrow 0$, $b_X(\omega_g) \to 2 b_X(0)$ with symmetric-channel Bragg weight vanishing for every fixed $g > 0$. | [`order_zero`](Solution.lean#L224) · [`same_zero`](Solution.lean#L265) · [`right_limit`](Solution.lean#L268) · [`strict_jump`](Solution.lean#L273) · [`order_positive_line`](Solution.lean#L227) · [`weak_explicit`](Solution.lean#L247) · [`weak_phase`](Solution.lean#L300) · [`symmetric_vanishes`](Solution.lean#L293) |
| Variational ground-state energy bounds | For every $g \ge 0$ and sufficiently large even boxes, $-E_0 / (J N)$ strictly exceeds $0.66877850 + 0.057545 g$, $0.52347142 + 0.23074212 g$, and $\max(0.53658568 + 0.22341400 g,\; 0.53328536 + 0.22529489 g)$. | [`energy`](Solution.lean#L122) · [`ridge_energy`](Solution.lean#L126) · [`ladder_energy`](Solution.lean#L131) |
| Finite-box peak & arbitrary window convergence | Along any sequence approaching $\omega$, the finite-volume staggered peak converges to $b_X(\omega)$; any window of size $\lvert F \rvert \ge M^2$ obeys $\mathrm{moment}(\omega, F) \le b_X(\omega) + 5(1+g)/M$; any diverging window sequence converges to $b_X(\omega)$. | [`peak_limit`](Solution.lean#L278) · [`window_rate`](Solution.lean#L283) · [`all_windows`](Solution.lean#L288) |
| Strong-coupling uniform gap & disordered phase | For $g \ge 4.9752$: $E_1 - E_0 \ge J(g - 939/200) \ge 1401 J/5000$ uniformly over all $L = 2(n+1) \ge 2$ ($\ge 61 J/200$ for $g \ge 5$), $b_X(\omega) = 0$, $D_\alpha = 0$. At $L = 2$, the bound holds from $g \ge 4.7$; an earlier uniform bound holds for $g \ge 493/96$ with slope $g - 101/20$. | [`strong_sharp`](Solution.lean#L113) · [`strong_phase`](Solution.lean#L138) · [`strong`](Solution.lean#L104) · [`side_two`](Solution.lean#L92) · [`side_four`](Solution.lean#L95) · [`uniform_margin_below`](Solution.lean#L152) · [`uniform_margin`](Solution.lean#L147) |
| Phase boundary existence | $\mathcal{O}$ has at least one boundary point in $[1.8524, 4.9752]$ (and in $[g, 4.9752]$ for any $g \in \mathcal{O}$). | [`boundary`](Solution.lean#L313) · [`boundary_from_order`](Solution.lean#L160) · [`no_order`](Solution.lean#L157) |

### Scope and relation to `Target.Full`

The stronger benchmark [`Bilayer.Target.Full`](Spec.lean#L115) declared in
[`Spec.lean`](Spec.lean) asks for $b_X \ge 1 / 20000$ up to $g = 1.98$,
$b_X \ge 1 / 2500$ across $[0, 1.9]$, $b_X \ge 1 / 1000$ across $[0.3, 1.5]$,
and the linear gap $E_1 - E_0 \ge J (g - 939 / 200)$ from $g = 4.7$.
To keep all claims exact:

1. **Certified vs. uncertified coupling windows.** The $1 / 1000$ floor on
   $[0.3, 1.5]$ (in fact on $[0.027735, 1.8184]$) and the $L = 2$ gap bound
   from $g = 4.7$ are proved. The remaining intervals $(1.8524, 1.98]$ for
   $b_X \ge 1 / 20000$, $[0.0000835, 0.024266)$ and $(1.8398, 1.9]$ for
   $b_X \ge 1 / 2500$, and $[4.7, 4.9752)$ for the $L \ge 4$ uniform gap remain
   open in this formalization; [`Target.Certified`](Bilayer/VerifiedRange.lean#L29)
   records the proved interval $[0, 1.8524]$ and strong-coupling threshold
   $4.9752$.
2. **No monotonicity or critical-point uniqueness claimed.** The theorems do
   not assert monotonicity of $b_X(g)$, uniqueness of the critical coupling
   $g_c \in [1.8524, 4.9752]$, a specific numerical critical ratio (QMC places
   $g_c \approx 2.522$), or nonanalyticity of the ground-state energy density.

## Repository layout

This repository is a self-contained Lean 4 / Mathlib Lake package containing all
source modules and integer certificates directly (no external certificate
archive is needed at build time):

- [`Spec.lean`](Spec.lean) — independent specification of the Hamiltonian,
  spectral gap, optical response limits, ordered set, and `Target.Full`
  (118 lines).
- [`Bilayer/VerifiedRange.lean`](Bilayer/VerifiedRange.lean) — independent
  specification of `Target.Certified` on $[0, 1.8524]$ and $[4.9752, \infty)$.
- [`Solution.lean`](Solution.lean) — public proof entry point exposing all 50
  theorems in `Bilayer.Solution`.
- [`Check.lean`](Check.lean) — standalone type, usage, and transitive axiom
  audit scanning all 10,923 project modules (205,432 declarations).
- [`Bilayer/`](Bilayer/) — 7,692 Lean modules implementing the bilayer model,
  finite-volume uniqueness, bulk compactness, reflection positivity, Gaussian
  domination, optical Drude weight bounds, zero-coupling jump, weak-coupling
  certificates on $[0, 0.022]$ (`Bilayer/Iris/`, 4,321 modules), frequency-moment
  and quintic certificates on $[0.021948, 1.8524]$, variational strip bounds
  (`Bilayer/Field/`, `Bilayer/Ladder/`), and strong-coupling triplet cluster
  bounds (`Bilayer/Triplet/`, `Bilayer/Below/`, `Bilayer/Seventh/`, etc.).
- [`Single/`](Single/) — 3,229 Lean modules (`Single/XY/` and `Single/XXZ/`)
  providing the isotropic single-layer square-lattice order proof and atlas
  tables used at $g = 0$ and in the weak-coupling bridge (reused from
  `takkyu2/square-xxz-lean`).
- [`scripts/`](scripts/) — the reproducible build and audit runner
  [`scripts/verify.sh`](scripts/verify.sh), memory-bounded Lake batch schedulers
  (`build_single.py`, `build_groups.py`, `build_seventh.py`, `build_iris.py`,
  `build_mix.py`), certificate regeneration checks (`check_iris_sources.py`,
  `generate_iris.sh`), and optional untrusted discovery/proposal scripts (never
  imported by any proof).
- [`inputs/`](inputs/) — witness input files used by the optional certificate
  regeneration scripts (`IrisStart.npz`, `IrisEnd.npz`, `IrisLabels.txt`,
  `Later9.txt`, `Rails.npz`, `Ridge.npz`, `Spur.npz`; never read by Lean during
  proof verification).
- [`docs/`](docs/) — full theorem catalogue ([`Theorems.md`](docs/Theorems.md)),
  mathematical proof roadmap ([`Proof.md`](docs/Proof.md)), verification and
  reproduction report ([`Verification.md`](docs/Verification.md)), provenance
  and attribution record ([`Sources.md`](docs/Sources.md)), coefficient tables
  read by optional generator scripts (`layer-coefficients.txt`,
  `six-orbits.txt`, `six-upper.txt`), and archived verification logs and
  SHA-256 manifest under [`docs/verification/`](docs/verification/).

## Verification and reproduction

Dependencies are pinned to Lean `v4.36.0`
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `v4.36.0`
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json).

Because the self-contained checkout spans 11,043 files (780.00 MiB total,
including 10,941 `.lean` files totaling 770.39 MiB, largest single file
12.37 MiB) and the heaviest kernel reductions require over 60 GiB RAM on Linux
x86-64, this repository exceeds the 500 MiB / 32 GiB limits of automated Palomar
runners and is verified directly by the standard Lean 4.36.0 kernel (40,099 Lake
jobs, exit 0, 205,432 declarations across 10,923 project modules audited in
[`docs/verification/verification.log`](docs/verification/verification.log)).

On a Linux x86-64 machine with Elan, Git, Python 3, and sufficient memory
($\ge 80$ GiB RAM for a full cold build):

```sh
lake exe cache get
sh scripts/verify.sh
```

`scripts/verify.sh` prebuilds the largest generated tables in memory-bounded
batches, then runs an unconditional `lake build` of `Solution` and `Check`
followed by `lake env lean -j1 -DautoImplicit=false Check.lean`. Full details,
dependency commits, and SHA-256 digests are recorded in
[`docs/Verification.md`](docs/Verification.md).

## Provenance and licensing

Authored and maintained by Kou Misaki (Sakana AI,
[ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)), and
released under the [Apache License 2.0](LICENSE) (see [`NOTICE`](NOTICE) and
[`docs/Sources.md`](docs/Sources.md) for attribution of modules adapted from
[`takkyu2/honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean)
and [`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)).
Under the author's research direction and specification review, the mathematical
proofs, Lean 4 formalization, and certificate generators were developed with
OpenAI Codex on Lean 4.36.0 and Mathlib v4.36.0.
