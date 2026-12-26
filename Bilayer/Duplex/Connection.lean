module

public import Bilayer.Duplex.Receipt
public import Bilayer.Duplex.Compensation
public import Bilayer.Reduction.Weak
public import Bilayer.Isolated.Zero

/-! Apply both endpoints in a single finite-volume state before taking the bulk limit. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Dots (Index Verified)
open Dots.Atlas (Pages Slice rates sumNat spread)
open Both.Atlas (Profits Compensation)
open Both.Sheet (Combined collected scoreAt)
open Bilayer.Order (rungC)

set_option maxHeartbeats 3000000

def control (s : Slice) := Sheet.weight Atlas.Mix.codes 512 s ≤ 7083549724304467820544

theorem controlled {s : Slice} (h : control s) (w : World) :
    |collected Atlas.Mix.codes 512 w s / 7083549724304467820544| ≤ 1 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 7083549724304467820544),
    div_le_iff₀ (by norm_num),one_mul]
  apply (Sheet.weight_bound ..).trans
  exact_mod_cast (show Sheet.weight Atlas.Mix.codes 512 s ≤ 7083549724304467820544 from h)

/-- A finite-volume estimate to be used along the very same sequence of ground
vectors as the optical and Bragg limits. -/
def Guarantee :=
  ∀ᶠ w in large, w.g ≤ 0.022 → 0.33438925 + 0.0287725*w.g ≤ energy w w.g →
    1/20000 ≤ Bilayer.Layer.bill w.u

theorem certify {p q r s t u : Slice} {l m n z v : Pages} {i j : ℕ → ℤ} {f h : Index}
    (hin : Combined Atlas.Mix.codes 512 p q r s t u scoreAt)
    (h2 : control r) (h3 : control s) (h4 : control t) (h5 : control u)
    (hl : Profits Atlas.Mix.codes 512 l) (hm : Profits Atlas.Mix.codes 512 m)
    (hn : Profits Atlas.Mix.codes 512 n)
    (hv : Compensation Atlas.Mix.codes 512 z v 9549129533616)
    (hf : Verified (rates (unmarked Atlas.Mix.codes) i f) 0 512)
    (hf' : sumNat f 512 = 3292207603197319845017988000)
    (hz : Verified (Dots.closed ∘ Atlas.startPage (spread p) z l i) 0 512)
    (hh : Verified (rates (unmarked Atlas.Mix.codes) j h) 0 512)
    (hh' : sumNat h 512 = 20298437277792408779392287648)
    (hy : Verified (Dots.closed ∘ Atlas.endPage (spread p) (spread q) (spread r)
      (spread s) (spread t) (spread u) v m n j) 0 512) : Guarantee := by
  filter_upwards [hin,hl,hm,hn,hv] with w hw hl' hm' hn' hv' hg hu
  obtain ⟨a,ha,ha'⟩ := hl'
  obtain ⟨b,hb,hb'⟩ := hm'
  obtain ⟨c,hc,hc'⟩ := hn'
  obtain ⟨x,y,hx,hv0,hxy⟩ := hv'
  have H := Sheet.collected_amount Atlas.Mix.codes 512 w
  have L := Atlas.at_start (H p) hx ha ha' hf hf' hz
  have R := Atlas.at_end (H p) (H q) (H r) (H s) (H t) (H u) hv0 hb hc hb' hc' hh hh' hy
  have hs : 0 ≤ w.g/0.022 := div_nonneg w.nonneg (by norm_num)
  have hs' : w.g/0.022 ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ) < 0.022)).mpr (by simpa using hg)
  have he : 0.022*(w.g/0.022) = w.g := by ring
  change 0.33438925 + 0.0287725*w.g ≤ target w + 3/4*w.g*rungC w.u at hu
  have hbnd := Interval.lower hs hs' (Bilayer.Order.rungC_nn w.nonneg w.ground)
    (u:=target w) (x:=x) (y:=y) (by rw [he]; exact hu) (by rw [he]; exact hxy)
    L R (controlled h2 w) (controlled h3 w) (controlled h4 w) (controlled h5 w)
  rw [he] at hbnd
  have hscore : 0.020731 + 1/20000 ≤ scoreAt w / 7083549724304467820544 := by
    apply hbnd.trans
    rw [hw,Interval.exactValue]
    exact le_of_eq (by ring)
  rw [scoreAt,show (Bands.Spins.scale:ℝ) = 7083549724304467820544 by
    norm_num [Bands.Spins.scale,Bands.Factor.unitPrice]] at hscore
  unfold Sheet.C0 Sheet.T0 at hscore
  rw [Bilayer.Layer.bill]
  linarith only [hscore,Dots.Atlas.singlet_fee]

theorem Guarantee.bill (h : Guarantee) {g : ℝ} (hg : 0 ≤ g) (ht : g ≤ 0.022) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Bilayer.Wave (Bilayer.box n g),
      Bilayer.Ground (Bilayer.box n g) u → 1/20000 ≤ Bilayer.Layer.bill u := by
  filter_upwards [from_boxes h,floor_energy hg] with n hi he u hu
  exact hi g u hg hu ht (he u hu)

theorem Guarantee.order (h : Guarantee) {g : ℝ} (hg : 0 ≤ g) (ht : g ≤ 0.022)
    {ω : Bilayer.State} (hω : Bilayer.Bulk g ω) : 1/20000 ≤ Bilayer.bragg ω := by
  rcases hg.eq_or_lt with h0|h0
  · subst g
    exact le_trans (by norm_num) (Bilayer.Isolated.zero_minimum hω)
  exact (Bilayer.Layer.bulk h0 (by linarith) hω (h.bill hg ht)).trans
    (mul_le_of_le_one_left (Bilayer.bragg_nonneg hω) Layers.Sheet.rate_le)

end XY.Square.Layers.Both
