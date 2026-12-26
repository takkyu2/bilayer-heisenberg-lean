# Sources and Attribution

All modules in this repository are released under the
[Apache License, Version 2.0](../LICENSE). This document records the provenance
of modules reused or adapted from earlier companion formalizations by the same
author.

## 1. Upstream finite-volume, optical, and reflection-positivity core

Selected structural modules in [`Spec.lean`](../Spec.lean) and
[`Bilayer/`](../Bilayer/) are adapted from
[`takkyu2/honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean)
(Zenodo: [`10.5281/zenodo.25307449`](https://doi.org/10.5281/zenodo.25307449),
Apache-2.0):

* **Exchange Hamiltonian and singlet uniqueness:** `Bilayer/Model.lean`,
  `Bilayer/Weighted.lean`, and `Bilayer/Singlet.lean` generalize the
  single-coupling bipartite swap model to five nonnegative bond weights
  distinguishing vertical rungs and the four in-plane directions.
  The bilayer periodic geometry, edge multiplicity accounting, zero-coupling
  layer decoupling, and product-ground-state uniqueness (`Geometry.lean`,
  `Bonds.lean`, `Decouple.lean`, `Selection.lean`) are specific to this
  formalization.
* **Bulk limits and window averages:** `Bilayer/Bulk.lean` adapts local
  compactness, Følner boundary estimates, and square-window convergence to the
  weighted bilayer setting.
* **Optical spin response:** `Spec.lean` and `Bilayer/{Series,Operators,Patch,
  Kernel,Probe,Measures,Excitation,Optics}.lean` adapt the Pauli commutator
  expansion, moment-growth bounds, and Stieltjes spectral representation to the
  two-layer spin density with shared in-plane phase and real rung coupling.
* **Reflection positivity and Gaussian domination:**
  `Bilayer/{Reflection,Folding,Gauge}.lean` generalize the reflection, folding,
  and gauge modules to nonnegative reflection-symmetric real couplings, while
  `Bilayer/{Arc,Walls,Gaussian}.lean` implement the three bilayer reflection
  planes and unconditional finite-box Gaussian domination.

## 2. Single-layer square-lattice formalization and Gram utilities

The single-layer isotropic square-lattice proof and selected certificate
infrastructure are reused or adapted from
[`takkyu2/square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean)
(Zenodo: [`10.5281/zenodo.25539691`](https://doi.org/10.5281/zenodo.25539691),
Apache-2.0):

* **Bundled single-layer closure (`Single/XY/` and `Single/XXZ/`):** The 3,229
  Lean modules under [`Single/`](../Single/) form the complete import closure
  needed for the isotropic single-layer ground-state Néel order bound at $g = 0$
  and the weak-coupling bridge (`Bilayer/Isolated/` and `Bilayer/Iris/`),
  including the generated single-layer atlas certificates archived in Zenodo
  `10.5281/zenodo.25539691`. Bundling the closure makes this Lake package
  self-contained without external archive fetches. Two interface files were
  adjusted locally (`Single/XXZ/AtlasEnergy.lean` imports
  `XXZ.SheetData.PlaneLower` directly, and
  `Single/XXZ/Sheet/Gram/FastProof.lean` forwards to `Bilayer.Gram.FastProof`).
* **Integer Gram verification (`Bilayer/Gram/`):** The seven modules in
  `Bilayer/Gram/` adapt the integer inner-product and positive-semidefiniteness
  verifiers from `XXZ/Sheet/Gram/` with narrowed module imports.
* **Bilayer strip-transfer and two-layer commutator architecture:**
  `Bilayer/Ladder/Room.lean` and `Bilayer/Ladder/Space.lean` adapt the signed
  transfer-matrix propagation from `Single/XXZ/Sheet/Strip/` to interleaved
  bilayer strips with rung coupling, and `Bilayer/Duplex/` extends the
  single-layer dot/atlas commutator machinery to physical two-layer rungs.

## 3. Optional discovery and certificate-generation scripts

The Python and auxiliary Lean scripts in [`scripts/`](../scripts/) (and the
input tables in [`inputs/`](../inputs/), `docs/layer-coefficients.txt`,
`docs/six-orbits.txt`, and `docs/six-upper.txt`) document how integer
certificate candidates were discovered and formatted. None of these scripts or
data files are imported or evaluated by the Lean proof; every mathematical
inequality is verified independently by the Lean 4.36.0 kernel.
