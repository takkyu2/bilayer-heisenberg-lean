# Theorem Index

This document lists all specifications in [`Spec.lean`](../Spec.lean) and
[`Bilayer/VerifiedRange.lean`](../Bilayer/VerifiedRange.lean) and all **50
public theorems** exposed in `Bilayer.Solution`
([`Solution.lean`](../Solution.lean)). Every theorem is independently type- and
axiom-checked in [`Check.lean`](../Check.lean) against the allowlist
`[propext, Classical.choice, Quot.sound]`.

## 1. Specification targets (`Bilayer.Target`)

| Target | File | Mathematical statement | Status in `Solution.lean` |
| --- | --- | --- | --- |
| `Existence` | [`Spec.lean`](../Spec.lean#L96) | For all $g \ge 0$, canonical ground states exist on every even box, bulk accumulation points exist, and along every Følner sequence $\mathrm{moment}(\omega, D_m) \to b_X(\omega)$. | Proved ([`existence`](../Solution.lean#L76)) |
| `Drude` | [`Spec.lean`](../Spec.lean#L104) | For all $0 \le g \le 99/50$, $\omega \in \mathrm{Bulk}(g)$, and lattice axis $a$, there exists $D$ with $\mathrm{Optical}(g, \omega, \mathrm{axis}(a), D)$ and $4 b_X(\omega)^2 \le D$. | Proved ([`drude`](../Solution.lean#L171), and in fact for all $g \ge 0$ in [`optical_lower`](../Solution.lean#L166)) |
| `OrderInterval` | [`VerifiedRange.lean`](../Bilayer/VerifiedRange.lean#L13) | For all $0 \le g \le 18524/10000$ and $\omega \in \mathrm{Bulk}(g)$, $1/20000 \le b_X(\omega)$. | Proved ([`order_interval`](../Solution.lean#L320)) |
| `TransportInterval` | [`VerifiedRange.lean`](../Bilayer/VerifiedRange.lean#L16) | For all $0 \le g \le 18524/10000$, $\omega \in \mathrm{Bulk}(g)$, and axis $a$, there exists a unique $D$ satisfying $\mathrm{Optical}$, $4 b_X(\omega)^2 \le D$, and $1/10^8 \le D$. | Proved ([`transport_interval`](../Solution.lean#L329)) |
| `StrongInterval` | [`VerifiedRange.lean`](../Bilayer/VerifiedRange.lean#L20) | For all $g \ge 49752/10000$: unique ground state up to phase on all boxes, $\mathrm{UniformGap}(g, g - 939/200)$, $E_1 - E_0 \ge J(g - 939/200)$ for all $J > 0, n$, and $b_X(\omega) = 0$, $\mathrm{Optical}(g, \omega, \mathrm{axis}(a), 0)$ for all $\omega \in \mathrm{Bulk}(g)$. | Proved ([`strong_phase`](../Solution.lean#L138)) |
| `BoundaryInterval` | [`VerifiedRange.lean`](../Bilayer/VerifiedRange.lean#L26) | There exists $g \in [18524/10000, 49752/10000]$ in $\partial\mathcal{O}$. | Proved ([`boundary`](../Solution.lean#L313)) |
| `Certified` | [`VerifiedRange.lean`](../Bilayer/VerifiedRange.lean#L29) | Conjunction `Existence ∧ OrderInterval ∧ Drude ∧ TransportInterval ∧ StrongInterval ∧ BoundaryInterval`. | Proved ([`certified`](../Solution.lean#L341)) |
| `Full` | [`Spec.lean`](../Spec.lean#L115) | Stronger original benchmark (`Order` up to $99/50$ and $1/2500$ on $[0, 19/10]$, `Strong` from $47/10$, `Boundary` in $[99/50, 47/10]$). | Partially open (see [`README.md`](../README.md)) |

## 2. Complete list of public theorems in `Bilayer.Solution` (50 theorems)

### Existence, finite-volume structure, and universal optical transport

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 1 | [`existence`](../Solution.lean#L76) | Proves `Target.Existence` for all $g \ge 0$. |
| 2 | [`finite`](../Solution.lean#L78) | For all $g \ge 0$, $J > 0$, $n \in \mathbb{N}$: a ground state exists, every ground state is `Selected` and an $SU(2)$ `Singlet` unique up to global phase, and $E_0(J, g, n) < E_1(J, g, n)$. |
| 3 | [`optics`](../Solution.lean#L87) | For every $\omega \in \mathrm{Bulk}(g)$ and any in-plane direction $\alpha \in \mathbb{R}^2$, there exists a unique $D \ge 0$ with `Optical g ω α D`. |
| 4 | [`optical_lower`](../Solution.lean#L166) | For every $\omega \in \mathrm{Bulk}(g)$ (at any $g \ge 0$) and both axes $a \in \lbrace \mathrm{false}, \mathrm{true} \rbrace$, there exists a unique $D$ with `Optical g ω (axis a) D` and $4 b_X(\omega)^2 \le D$. |
| 5 | [`drude`](../Solution.lean#L171) | Proves `Target.Drude`. |

### Connected ordered interval ($0 \le g \le 1.8524$) and master package

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 6 | [`order_interval`](../Solution.lean#L320) | For all $0 \le g \le 18524/10000$ and $\omega \in \mathrm{Bulk}(g)$, $1/20000 \le b_X(\omega)$. |
| 7 | [`ordered_interval`](../Solution.lean#L326) | For all $0 \le g \le 18524/10000$, $g \in \mathrm{ordered}$. |
| 8 | [`transport_interval`](../Solution.lean#L329) | For all $0 \le g \le 18524/10000$, $\omega \in \mathrm{Bulk}(g)$, and axis $a$, there exists a unique $D$ with `Optical g ω (axis a) D`, $4 b_X(\omega)^2 \le D$, and $1/10^8 \le D$. |
| 9 | [`gapless_interval`](../Solution.lean#L337) | For all $0 \le g \le 18524/10000$ and $J > 0$, $E_1(J, g, n) - E_0(J, g, n) \to 0$ as $n \to \infty$. |
| 10 | [`certified`](../Solution.lean#L341) | Proves `Target.Certified`. |

### Intermediate- and strong-order subintervals ($0.021948 \le g \le 1.8524$)

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 11 | [`order`](../Solution.lean#L173) | For $21948/10^6 \le g \le 18524/10^4$ and $\omega \in \mathrm{Bulk}(g)$, $1/20000 \le b_X(\omega)$. |
| 12 | [`order_middle`](../Solution.lean#L176) | For $24266/10^6 \le g \le 18398/10^4$ and $\omega \in \mathrm{Bulk}(g)$, $1/2500 \le b_X(\omega)$. |
| 13 | [`order_inner`](../Solution.lean#L179) | For $3/10 \le g \le 3/2$ and $\omega \in \mathrm{Bulk}(g)$, $1/1000 \le b_X(\omega)$. |
| 14 | [`order_extended`](../Solution.lean#L182) | For $27735/10^6 \le g \le 18184/10^4$ and $\omega \in \mathrm{Bulk}(g)$, $1/1000 \le b_X(\omega)$. |
| 15 | [`order_quarter`](../Solution.lean#L185) | For $1/4 \le g \le 3/2$ and $\omega \in \mathrm{Bulk}(g)$, $1/1000 \le b_X(\omega)$. |
| 16 | [`inner_transport`](../Solution.lean#L188) | For $27735/10^6 \le g \le 18184/10^4$, $\omega \in \mathrm{Bulk}(g)$, and axis $a$, unique $D$ with `Optical` and $1/250000 \le D$. |
| 17 | [`middle_transport`](../Solution.lean#L195) | For $24266/10^6 \le g \le 18398/10^4$, $\omega \in \mathrm{Bulk}(g)$, and axis $a$, unique $D$ with `Optical` and $1/1562500 \le D$. |
| 18 | [`ordered_transport`](../Solution.lean#L202) | For $21948/10^6 \le g \le 18524/10^4$, $\omega \in \mathrm{Bulk}(g)$, and axis $a$, unique $D$ with `Optical` and $1/10^8 \le D$. |
| 19 | [`gapless_of_mem`](../Solution.lean#L210) | For any $g \in \mathrm{ordered}$ and $J > 0$, $E_1(J, g, n) - E_0(J, g, n) \to 0$ as $n \to \infty$. |
| 20 | [`gapless`](../Solution.lean#L218) | For $21948/10^6 \le g \le 18524/10^4$ and $J > 0$, $E_1(J, g, n) - E_0(J, g, n) \to 0$. |

### Zero coupling, small positive coupling, and exact factor-of-two jump

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 21 | [`order_zero`](../Solution.lean#L224) | For every $\omega \in \mathrm{Bulk}(0)$, $27/20000 \le b_X(\omega)$. |
| 22 | [`order_positive_line`](../Solution.lean#L227) | For every $g > 0$ and $\omega \in \mathrm{Bulk}(g)$, $0.002723 - 27.813 g \le b_X(\omega)$. |
| 23 | [`order_small`](../Solution.lean#L231) | For $0 \le g \le 0.000096$ and $\omega \in \mathrm{Bulk}(g)$, $1/20000 \le b_X(\omega)$. |
| 24 | [`order_small_middle`](../Solution.lean#L235) | For $0 \le g \le 0.0000835$ and $\omega \in \mathrm{Bulk}(g)$, $1/2500 \le b_X(\omega)$. |
| 25 | [`order_small_inner`](../Solution.lean#L239) | For $0 \le g \le 0.0000619$ and $\omega \in \mathrm{Bulk}(g)$, $1/1000 \le b_X(\omega)$. |
| 26 | [`gapless_small`](../Solution.lean#L243) | For $0 \le g \le 0.0000979$ and $J > 0$, $E_1(J, g, n) - E_0(J, g, n) \to 0$. |
| 27 | [`weak_explicit`](../Solution.lean#L247) | For $0 \le g \le 0.0000493$ and $\omega \in \mathrm{Bulk}(g)$, $27/20000 \le b_X(\omega)$ and along both axes unique $D$ with $729/10^8 \le D$. |
| 28 | [`order_weak`](../Solution.lean#L256) | There exists $\delta > 0$ such that for all $0 \le g \le \delta$ and $\xi \in \mathrm{Bulk}(g)$, $27/20000 \le b_X(\xi)$. |
| 29 | [`order_positive_near`](../Solution.lean#L261) | For every $b < 27/10000$, there exists $\delta > 0$ such that for all $0 < g \le \delta$ and $\xi \in \mathrm{Bulk}(g)$, $b \le b_X(\xi)$. |
| 30 | [`same_zero`](../Solution.lean#L265) | Any two bulk accumulation points $\omega, \xi \in \mathrm{Bulk}(0)$ have identical Bragg weight: $b_X(\omega) = b_X(\xi)$. |
| 31 | [`right_limit`](../Solution.lean#L268) | For any $\omega \in \mathrm{Bulk}(0)$ and any selection $g \mapsto \xi(g) \in \mathrm{Bulk}(g)$ ($g > 0$), $b_X(\xi(g)) \to 2 b_X(\omega)$ as $g \downarrow 0$. |
| 32 | [`strict_jump`](../Solution.lean#L273) | For any $\omega \in \mathrm{Bulk}(0)$, there exists $\delta > 0$ such that for all $0 < g \le \delta$ and $\xi \in \mathrm{Bulk}(g)$, $b_X(\omega) + 27/40000 \le b_X(\xi)$. |
| 33 | [`weak_phase`](../Solution.lean#L300) | There exists $\delta > 0$ such that for all $0 \le g \le \delta$: $g \in \mathrm{ordered}$, $E_1 - E_0 \to 0$, and for every $\xi \in \mathrm{Bulk}(g)$ and axis $a$ unique $D$ satisfies $729/10^8 \le D$. |

### Finite-box resolution, window rates, and symmetric-channel vanishing

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 34 | [`peak_limit`](../Solution.lean#L278) | Along any approaching sequence $(N_k, \psi_k) \to \omega$, the finite-volume staggered peak `Order.peak (ψ k)` converges to $b_X(\omega)$. |
| 35 | [`window_rate`](../Solution.lean#L283) | For any $\omega \in \mathrm{Bulk}(g)$, $M > 0$, and finite window $F$ with $M^2 \le \lvert F \rvert$, $\mathrm{moment}(\omega, F) \le b_X(\omega) + 5(1+g)/M$. |
| 36 | [`all_windows`](../Solution.lean#L288) | For any $\omega \in \mathrm{Bulk}(g)$ and any sequence of windows with $\lvert D_k \rvert \to \infty$, $\mathrm{moment}(\omega, D_k) \to b_X(\omega)$. |
| 37 | [`symmetric_vanishes`](../Solution.lean#L293) | For any fixed $g > 0$, diverging ground-state sequence, and sequence of windows with $\lvert D_k \rvert \to \infty$ eventually embedding injectively into the torus, the layer-symmetric staggered moment `Resolution.symmetric (D k) (ψ k)` converges to $0$. |

### Variational ground-state binding energy bounds

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 38 | [`energy`](../Solution.lean#L122) | For each $g \ge 0$ and all sufficiently large even boxes, every ground state satisfies $-E_0 / (J N) > 0.66877850 + 0.057545 g$. |
| 39 | [`ridge_energy`](../Solution.lean#L126) | For each $g \ge 0$ and all sufficiently large even boxes, every ground state satisfies $-E_0 / (J N) > 0.52347142 + 0.23074212 g$. |
| 40 | [`ladder_energy`](../Solution.lean#L131) | For each $g \ge 0$ and all sufficiently large even boxes, every ground state satisfies $-E_0 / (J N) > \max(0.53658568 + 0.22341400 g,\; 0.53328536 + 0.22529489 g)$. |

### Strong-coupling uniform spectral gap and phase boundary

| # | Declaration | Statement summary |
| ---: | --- | --- |
| 41 | [`side_two`](../Solution.lean#L92) | At $L = 2$ ($n = 0$), for all $g \ge 47/10$ and $J > 0$, $J(g - 939/200) \le E_1(J, g, 0) - E_0(J, g, 0)$. |
| 42 | [`side_four`](../Solution.lean#L95) | At $L = 4$ ($n = 1$), for all $g \ge 49752/10000$ and $J > 0$, $J(g - 939/200) \le E_1(J, g, 1) - E_0(J, g, 1)$. |
| 43 | [`strong`](../Solution.lean#L104) | For all $g \ge 493/96$: `UniformGap g (g - 101/20)`, $E_1 - E_0 \ge J(g - 101/20)$ for all $J > 0, n$, and for all $\omega \in \mathrm{Bulk}(g)$, $b_X(\omega) = 0$ and `Optical g ω α 0` for all directions $\alpha$. |
| 44 | [`strong_sharp`](../Solution.lean#L113) | For all $g \ge 49752/10000$: `UniformGap g (g - 939/200)`, $E_1 - E_0 \ge J(g - 939/200)$ for all $J > 0, n$, and for all $\omega \in \mathrm{Bulk}(g)$, $b_X(\omega) = 0$ and `Optical g ω α 0` for all directions $\alpha$. |
| 45 | [`strong_phase`](../Solution.lean#L138) | Proves `Target.StrongInterval` for all $g \ge 49752/10000$. |
| 46 | [`uniform_margin`](../Solution.lean#L147) | For all $g \ge 5$, $J > 0$, $n \in \mathbb{N}$: $61 J / 200 \le E_1(J, g, n) - E_0(J, g, n)$. |
| 47 | [`uniform_margin_below`](../Solution.lean#L152) | For all $g \ge 49752/10000$, $J > 0$, $n \in \mathbb{N}$: $1401 J / 5000 \le E_1(J, g, n) - E_0(J, g, n)$. |
| 48 | [`no_order`](../Solution.lean#L157) | For all $g \ge 49752/10000$, $g \notin \mathrm{ordered}$. |
| 49 | [`boundary_from_order`](../Solution.lean#L160) | For any $g \in \mathrm{ordered}$, there exists $a \in [g, 49752/10000]$ with $a \in \partial\mathcal{O}$. |
| 50 | [`boundary`](../Solution.lean#L313) | There exists $a \in [18524/10000, 49752/10000]$ with $a \in \partial\mathcal{O}$. |
