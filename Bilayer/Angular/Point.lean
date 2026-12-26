module

public import Bilayer.Angular.Endpoint

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

/-! # Interpolation at the actual, two-dimensional momentum -/

def density (q w : Weights) (e : ℤ) (u : Wave (box n g)) (k : Mode n) :=
  Quintic.density q e u k + weight k.1 * (16 * Signal.value w u k)

variable {p : Price} {d : Shift} {q w : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}

theorem between (k : Rung n) {a b x y : ℝ} (h : a ≤ x)
    (h' : a + (1-(gamma k)^2)*b ≤ x + (1-(gamma k)^2)*y) :
    a + weight k*b ≤ x + weight k*y := by
  rcases le_total b y with he|he
  · exact add_le_add h (mul_le_mul_of_nonneg_left he (weight_bounds k).1)
  linarith only [h',mul_le_mul_of_nonneg_right (weight_bounds k).2 (sub_nonneg.mpr he)]

theorem plus_at (h : Quintic.Upper p q e) (ht : Quintic.Upper (endpoint p d) (lifted q w) e)
    (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u) (k : Rung n) :
    density q w e u (k,false) ≤
      (1+gamma k)*Quintic.spent p q e (gamma k)*(4*planeC u) +
      Quintic.spent p q e (gamma k)*(2*g*rungC u) + p.perMode (gamma k) +
      (if k = 0 then (massAt q.w:ℝ)*(vol (box n g)*peak u) else 0) +
      (weight k*((1+gamma k)*horner (gamma k) d.a)*(4*planeC u) +
       weight k*horner (gamma k) d.a*(2*g*rungC u) + weight k*horner (gamma k) d.d) := by
  have hh := Quintic.plus_at h hn hg hu k
  by_cases hk : k = 0
  · subst k
    simpa only [density,weight_zero 0 gamma_zero,zero_mul,add_zero] using hh
  have he := Quintic.plus_at ht hn hg hu k
  have hne := (gamma_lt hk).ne
  simp only [density,density_lift,Quintic.spent,Price.perMode,ite_eq_right hne,ite_eq_right hk,
    Price.rate,Price.charge,endpoint,eval_modify] at hh he ⊢
  refine le_trans (between (b:=16 * Signal.value w u (k,false)) (y:=(1+gamma k)*horner (gamma k) d.a*(4*planeC u) +
    horner (gamma k) d.a*(2*g*rungC u) + horner (gamma k) d.d) k hh ?_) ?_
  · exact he.trans_eq (by ring)
  exact le_of_eq (by ring)

theorem minus_at (h : Quintic.Lower p q e) (ht : Quintic.Lower (endpoint p d) (lifted q w) e)
    (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) :
    density q w e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + r*p.charge' (-gamma k) +
      (weight k*((1+ -gamma k)*horner (-gamma k) d.altA)*(4*planeC u) +
        r*(1000*(weight k*horner (-gamma k) d.altD))) := by
  have hh := Quintic.minus_at h hn hg hu hr hr' k
  have he := Quintic.minus_at ht hn hg hu hr hr' k
  simp only [density,density_lift,endpoint,Price.rate',Price.charge',eval_modify,neg_sq] at hh he ⊢
  refine le_trans (between (b:=16 * Signal.value w u (k,true)) (y:=(1+ -gamma k)*horner (-gamma k) d.altA*(4*planeC u) +
    r*(1000*horner (-gamma k) d.altD)) k hh ?_) ?_
  · exact he.trans_eq (by ring)
  exact le_of_eq (by ring)

end Bilayer.Angular
