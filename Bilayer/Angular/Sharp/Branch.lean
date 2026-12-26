module

public import Bilayer.Angular.Sharp.Lower
public import Bilayer.Quintic.Point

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


open Quintic

variable {b : Bool} {p : Price} {q : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}

theorem positive (h : Upper b p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) (hk₀ : region b (gamma k)) :
    Quintic.density q e u (k,false) ≤
      (1+gamma k)*spent p q e (gamma k)*(4*planeC u) +
      spent p q e (gamma k)*(2*g*rungC u) + p.perMode (gamma k) +
      if k = 0 then (massAt q.w:ℝ)*(vol (box n g)*peak u) else 0 := by
  simp only [Quintic.density,zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul,
    spectrum_zero]
  by_cases hk : k = 0
  · have hp : vol (box n g) * peak u = structureF u (0,false) :=
      mul_div_cancel₀ _ (vol_pos _).ne'
    have e := moments_fee (v:=amplitude 1 1 q.v) (b:=amplitude 1 1 q.b) hu h.1 (0,false)
    rw [spectrum_one hn hg hu] at e
    simp only [zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul,gamma_zero] at e
    rw [ite_eq_left hk,hk,gamma_zero,spent,ite_eq_left rfl,hp,mass_at]
    rw [Price.perMode,ite_eq_left rfl]
    linarith
  have hh := h.2 _ (abs_le.mp (gamma_bound k)).1 (gamma_lt hk) hk₀
  have he : Admits (lambda g (k,false)) (p.charge (gamma k))
      (amplitude (gamma k) 1 q.w) (p.rate (gamma k))
      (amplitude (gamma k) 1 q.v) (amplitude (gamma k) 1 q.b) (96*e) := by
    simpa [lambda,zeta,parityM,sublatticeSign] using hh
  have hf := spectral_bound hn hg hu he
  simp only [zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul] at hf
  rw [ite_eq_right hk,Price.perMode,ite_eq_right (gamma_lt hk).ne,spent,ite_eq_right (gamma_lt hk).ne]
  linarith

theorem rescale (h : Lower b p q e) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g)
    {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 1) (hk₀ : region b z) :
    Admits (4-4*z+2*g) (r*p.charge' z) (amplitude z (-1) q.w) (p.rate' z)
      (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e) := by
  obtain ⟨hl,hd,h⟩ := h z hz hz' hk₀
  have hk : 4-4*z+2*p.ratio ≤ r*(4-4*z+2*g) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz')]
  have hr₀ : 0 < r := by linarith
  refine ⟨pos_of_mul_pos_right (hl.trans_le hk) hr₀.le,by positivity,?_⟩
  intro t ht
  linarith [h t ht,mul_le_mul_of_nonneg_right hk hd.le]

theorem negative (h : Lower b p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) (hk₀ : region b (-gamma k)) :
    Quintic.density q e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + r*p.charge' (-gamma k) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (gamma_bound k)
  have he : Admits (lambda g (k,true)) (r*p.charge' (-gamma k))
      (amplitude (-gamma k) (-1) q.w) (p.rate' (-gamma k))
      (amplitude (-gamma k) (-1) q.v) (amplitude (-gamma k) (-1) q.b) (96*e) := by
    convert rescale h hr hr' (z:= -gamma k) (by linarith) (by linarith) hk₀ using 1
    simp only [lambda,zeta,parityM,sublatticeSign,ite_true,neg_one_mul]
    ring
  have hf := spectral_bound hn hg hu he
  simp only [Quintic.density,zeta,parityM,sublatticeSign,ite_true,neg_one_mul,spectrum_zero] at hf ⊢
  linarith


end Bilayer.Angular.Sharp
