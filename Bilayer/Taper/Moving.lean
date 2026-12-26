module

public import Bilayer.Taper.Polynomial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Taper.Moving
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

open Sharp
variable {p : Price} {d : Shift} {q w : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}
variable {C : Cover}

/-- A sufficient pointwise spectral bound. It also allows a decrease in the
angular cost despite using a nonnegative interpolation parameter. -/
def Sufficient (C : Cover) (c g r : ℝ) : Prop :=
  ∀ z : ℝ, z ≤ 1 → 0 < change C r z ∧
    4-4*z+2*c ≤ change C r z * (4-4*z+2*g)

theorem shifted {b : Bool} (hc : Sufficient C p.ratio g r)
    (h : Sharp.Lower b p q e)
    {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 1) (hk₀ : region b z) :
    Quintic.Admits (4-4*z+2*g) (change C r z*p.charge' z) (amplitude z (-1) q.w) (p.rate' z)
      (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e) := by
  obtain ⟨hl,hd,h⟩ := h z hz hz' hk₀
  obtain ⟨hr₀,hk⟩ := hc z hz'
  refine ⟨pos_of_mul_pos_right (hl.trans_le hk) hr₀.le,mul_pos hr₀ hd,?_⟩
  intro t ht
  linarith [h t ht,mul_le_mul_of_nonneg_right hk hd.le]

theorem negative {b : Bool} (hc : Sufficient C p.ratio g r)
    (h : Sharp.Lower b p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) (hk₀ : region b (-gamma k)) :
    Quintic.density q e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + change C r (-gamma k)*p.charge' (-gamma k) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (gamma_bound k)
  have he : Quintic.Admits (lambda g (k,true)) (change C r (-gamma k)*p.charge' (-gamma k))
      (amplitude (-gamma k) (-1) q.w) (p.rate' (-gamma k))
      (amplitude (-gamma k) (-1) q.v) (amplitude (-gamma k) (-1) q.b) (96*e) := by
    convert shifted hc h (z:= -gamma k) (by linarith) (by linarith) hk₀ using 1
    simp only [lambda,zeta,parityM,sublatticeSign,ite_true,neg_one_mul]
    ring
  have hf := Quintic.spectral_bound hn hg hu he
  simp only [Quintic.density,zeta,parityM,sublatticeSign,ite_true,neg_one_mul,spectrum_zero] at hf ⊢
  linarith

theorem minus_at (hc : Sufficient C p.ratio g r)
    (h : Quintic.Lower p q e) (ht : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) :
    density q w e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + change C r (-gamma k)*p.charge' (-gamma k) +
      (weight k*((1+ -gamma k)*horner (-gamma k) d.altA)*(4*planeC u) +
        change C r (-gamma k)*(1000*(weight k*horner (-gamma k) d.altD))) := by
  obtain ⟨b,hb⟩ := enters (-gamma k)
  have hh := negative (p:=p) (q:=q) (b:=b) (e:=e) hc
    (fun z hz hz' _ => h z hz hz') hn hg hu k hb
  have he := negative (p:=Sharp.endpoint b p d) hc (ht b) hn hg hu k hb
  have hz : zeta (k,true) = -gamma k := by simp [zeta,parityM,sublatticeSign]
  simp only [density,Sharp.density_lift,hz,Sharp.endpoint,Price.rate',Price.charge',Sharp.eval_modify] at hh he ⊢
  refine le_trans (Sharp.between (b:=b) (t:=16 * Signal.value w u (k,true)) (y:=(1+ -gamma k)*horner (-gamma k) d.altA*(4*planeC u) +
    change C r (-gamma k)*(1000*horner (-gamma k) d.altD)) k (.inr rfl) hh ?_) ?_
  · exact he.trans_eq (by ring)
  exact le_of_eq (by ring)

end Bilayer.Angular.Taper.Moving
