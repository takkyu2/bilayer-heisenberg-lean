module

public import Bilayer.Quintic.Zero

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # One inequality for each layer character at each momentum -/

def density (q : Weights) (e : ℤ) (u : Wave (box n g)) (k : Mode n) :=
  amplitude (zeta k) (parityM k) q.w * Dynamic.spectrum u k 0 +
  amplitude (zeta k) (parityM k) q.v * Dynamic.spectrum u k 2 -
  amplitude (zeta k) (parityM k) q.b * Dynamic.spectrum u k 3 - 96*e*Dynamic.spectrum u k 4

def spent (p : Price) (q : Weights) (e : ℤ) (z : ℝ) :=
  if z = 1 then fee (amplitude 1 1 q.v) (amplitude 1 1 q.b) (96*e) else p.rate z

variable {p : Price} {q : Weights} {r : ℝ} {e : ℤ} {u : Wave (box n g)}

theorem plus_at (h : Upper p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : Rung n) :
    density q e u (k,false) ≤
      (1+gamma k)*spent p q e (gamma k)*(4*planeC u) +
      spent p q e (gamma k)*(2*g*rungC u) + p.perMode (gamma k) +
      if k = 0 then (massAt q.w:ℝ)*(vol (box n g)*peak u) else 0 := by
  simp only [density,zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul,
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
  have hh := h.2 _ (abs_le.mp (gamma_bound k)).1 (gamma_lt hk)
  have he : Admits (lambda g (k,false)) (p.charge (gamma k))
      (amplitude (gamma k) 1 q.w) (p.rate (gamma k))
      (amplitude (gamma k) 1 q.v) (amplitude (gamma k) 1 q.b) (96*e) := by
    simpa [lambda,zeta,parityM,sublatticeSign] using hh
  have hf := spectral_bound hn hg hu he
  simp only [zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul] at hf
  rw [ite_eq_right hk,Price.perMode,ite_eq_right (gamma_lt hk).ne,spent,ite_eq_right (gamma_lt hk).ne]
  linarith

theorem lower_move (h : Lower p q e) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g)
    {z : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 1) :
    Admits (4-4*z+2*g) (r*p.charge' z) (amplitude z (-1) q.w) (p.rate' z)
      (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e) := by
  obtain ⟨hl,hd,h⟩ := h z hz hz'
  have hk : 4-4*z+2*p.ratio ≤ r*(4-4*z+2*g) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz')]
  have hr₀ : 0 < r := by linarith
  refine ⟨pos_of_mul_pos_right (hl.trans_le hk) hr₀.le,by positivity,?_⟩
  intro t ht
  linarith [h t ht,mul_le_mul_of_nonneg_right hk hd.le]

theorem minus_at (h : Lower p q e) (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) (k : Rung n) :
    density q e u (k,true) ≤
      (1+ -gamma k)*p.rate' (-gamma k)*(4*planeC u) + r*p.charge' (-gamma k) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (gamma_bound k)
  have he : Admits (lambda g (k,true)) (r*p.charge' (-gamma k))
      (amplitude (-gamma k) (-1) q.w) (p.rate' (-gamma k))
      (amplitude (-gamma k) (-1) q.v) (amplitude (-gamma k) (-1) q.b) (96*e) := by
    convert lower_move h hr hr' (z:= -gamma k) (by linarith) (by linarith) using 1
    simp only [lambda,zeta,parityM,sublatticeSign,ite_true,neg_one_mul]
    ring
  have hf := spectral_bound hn hg hu he
  simp only [density,zeta,parityM,sublatticeSign,ite_true,neg_one_mul,spectrum_zero] at hf ⊢
  linarith

end Bilayer.Quintic
