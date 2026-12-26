module

public import Bilayer.Layer.Origin

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

/-- Upper bound on the spatial moment bill. The state can be any bulk accumulation point.
The finite-size index tends to infinity before the spatial average defining the atom. -/
theorem bulk (hg : 0 < g) (hg' : g ≤ 4) {ω : State} (hω : Bulk g ω)
    {c : ℝ} (h : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u → c ≤ bill u) :
    c ≤ rate * bragg ω := by
  obtain ⟨N,ψ,hψ⟩ := hω
  have ht : Tendsto (fun j => rate * (peak (ψ j) + Resolution.zeroFee (N j) g))
      atTop (𝓝 (rate * bragg ω)) := by
    simpa using (((Resolution.peak_limit hψ).add
      ((Resolution.fee_zero g).comp hψ.2.1)).const_mul rate)
  apply le_of_forall_pos_le_add
  intro t ht'
  apply ge_of_tendsto (ht.add_const t)
  filter_upwards [hψ.2.1.eventually h,hψ.2.1.eventually (charge_bound ht')] with j hj he
  exact (hj _ (hψ.1 j).ground).trans (he g hg hg' _ (hψ.1 j).ground)

theorem bragg_of_bill (hg : 0 < g) (hg' : g ≤ 4) {ω : State} (hω : Bulk g ω)
    {b : ℝ} (h : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u → rate*b ≤ bill u) :
    b ≤ bragg ω :=
  le_of_mul_le_mul_left (bulk hg hg' hω h) rate_pos

end Bilayer.Layer
