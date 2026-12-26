module

public import Bilayer.Angular.Sharp.Branch
public import Bilayer.Angular.Point

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Sharp
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}


variable {p : Price} {d : Shift} {q w : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}

theorem plus_at (h : Quintic.Upper p q e) (ht : ∀ b, Sharp.Upper b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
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
  obtain ⟨b,hb⟩ := enters (gamma k)
  have he := positive (ht b) hn hg hu k hb
  have hz : zeta (k,false) = gamma k := by simp [zeta,parityM,sublatticeSign]
  have hne := (gamma_lt hk).ne
  simp only [density,density_lift,hz,Quintic.spent,Price.perMode,ite_eq_right hne,ite_eq_right hk,
    Price.rate,Price.charge,endpoint,eval_modify] at hh he ⊢
  refine le_trans (between (b:=b) (t:=16 * Signal.value w u (k,false)) (y:=(1+gamma k)*horner (gamma k) d.a*(4*planeC u) +
    horner (gamma k) d.a*(2*g*rungC u) + horner (gamma k) d.d) k (.inl rfl) hh ?_) ?_
  · exact he.trans_eq (by ring)
  exact le_of_eq (by ring)

theorem minus_at (h : Quintic.Lower p q e) (ht : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) :
    density q w e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + r*p.charge' (-gamma k) +
      (weight k*((1+ -gamma k)*horner (-gamma k) d.altA)*(4*planeC u) +
        r*(1000*(weight k*horner (-gamma k) d.altD))) := by
  have hh := Quintic.minus_at h hn hg hu hr hr' k
  obtain ⟨b,hb⟩ := enters (-gamma k)
  have he := negative (ht b) hn hg hu hr hr' k hb
  have hz : zeta (k,true) = -gamma k := by simp [zeta,parityM,sublatticeSign]
  simp only [density,density_lift,hz,endpoint,Price.rate',Price.charge',eval_modify] at hh he ⊢
  refine le_trans (between (b:=b) (t:=16 * Signal.value w u (k,true)) (y:=(1+ -gamma k)*horner (-gamma k) d.altA*(4*planeC u) +
    r*(1000*horner (-gamma k) d.altD)) k (.inr rfl) hh ?_) ?_
  · exact he.trans_eq (by ring)
  exact le_of_eq (by ring)


end Bilayer.Angular.Sharp
