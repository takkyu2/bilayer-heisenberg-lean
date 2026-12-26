module

public import Bilayer.Field.Carry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype



/-- The product with a reflected opposite layer now pays a rung energy
    linear in g, for *every* sufficiently large ground state. -/
theorem lower (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Wave (box n g), Ground (box n g) u → base g < binding u := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (reject hg)
  filter_upwards [eventually_gt_atTop k] with n hn
  intro u hu
  by_contra! hb
  let L := 2*n-1
  have he : side n = L+3 := by unfold side L; omega
  have h := hk (L+2) (by unfold L; omega)
  push_cast at h
  apply h
  convert from_ground he hg hu hb using 2
  ring

end Bilayer.Field
