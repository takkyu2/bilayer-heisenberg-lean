module

public import Bilayer.Taper.Moving

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Taper
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

open Sharp
variable {p : Price} {d : Shift} {q w : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}
variable {C : Cover}

theorem shifted {b : Bool} (hc : certified C p.ref)
    (h : Sharp.Lower b p q e) (hp : 0 < p.ratio)
    (hg : 0 ≤ g) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g)
    {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 1) (hk₀ : region b z) :
    Quintic.Admits (4-4*z+2*g) (change C r z*p.charge' z) (amplitude z (-1) q.w) (p.rate' z)
      (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e) :=
  Moving.shifted (fun _ hz => covers hc hp hz hg hr hr') h hz hz' hk₀

theorem negative {b : Bool} (hc : certified C p.ref) (hp : 0 < p.ratio)
    (h : Sharp.Lower b p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) (hk₀ : region b (-gamma k)) :
    Quintic.density q e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + change C r (-gamma k)*p.charge' (-gamma k) :=
  Moving.negative (fun _ hz => covers hc hp hz hg hr hr') h hn hg hu k hk₀

theorem minus_at (hc : certified C p.ref) (hp : 0 < p.ratio)
    (h : Quintic.Lower p q e) (ht : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) :
    density q w e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + change C r (-gamma k)*p.charge' (-gamma k) +
      (weight k*((1+ -gamma k)*horner (-gamma k) d.altA)*(4*planeC u) +
        change C r (-gamma k)*(1000*(weight k*horner (-gamma k) d.altD))) :=
  Moving.minus_at (fun _ hz => covers hc hp hz hg hr hr') h ht hn hg hu k

end Bilayer.Angular.Taper
