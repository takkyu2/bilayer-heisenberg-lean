module

public import Bilayer.Pole.Fourier

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Bilayer.Order Bilayer.Dynamic
open XY (Op ev ev_smul ev_sum filterOp)
variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 600000

abbrev Form (n : ℕ) := (Vertex n → ℝ) → ℝ

def Quadratic (Q : Form n) := ∃ D : Vertex n → Vertex n → ℝ,
  ∀ a, Q a = ∑ i, ∑ j, D i j * (a i*a j)

theorem quadratic_readout (v : XY.Wave (Vertex n)) (F : Op (Vertex n)) :
    Quadratic (readout v F) := by
  refine ⟨fun i j => (ev v (zBit i * (F * zBit j))).re,fun a => ?_⟩
  rw [readout,field,Finset.sum_mul,ev_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,ev_sum,Complex.re_sum,Matrix.smul_mul,Matrix.mul_smul,
    ev_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem quadratic_probe (hu : mass u = 1) (k : ℕ) : Quadratic (n:=n) (fun a => probe u a k) := by
  have h := quadratic_readout (changeBasis g u) ((shifted u)^k)
  obtain ⟨D,hD⟩ := h
  exact ⟨D,fun a => (readout_probe hu k a).symm.trans (hD a)⟩

theorem quadratic_pole (hu : mass u = 1) (t : ℝ) :
    Quadratic (n:=n) (fun a => spectral (box n g) u (wave a u) t) := by
  obtain ⟨D,hD⟩ := quadratic_readout (changeBasis g u) (filterOp (shifted u) t)
  exact ⟨D,fun a => (readout_spectral hu t a).symm.trans (hD a)⟩

def channel (Q : Form n) (p : Mode n) :=
  (Q (ar p) + Q (ai p)) / (4 * (Fintype.card (Mode n) : ℝ))

theorem channel_probe (u : Wave (box n g)) (p : Mode n) (k : ℕ) :
    channel (fun a => probe u a k) p = densityAt u p k := rfl

variable {Q : Form n}

theorem parseval (h : Quadratic Q) (a : Vertex n → ℝ) :
    ∑ t, Q (translate t a) = 4 * ∑ p, Complex.normSq (hat a p) * channel Q p := by
  obtain ⟨D,hD⟩ := h
  let V : ℝ := Fintype.card (Mode n)
  have hv : 0 < V := by unfold V; positivity
  have ht (p : Mode n) : Q (ar p) + Q (ai p) =
      ∑ i, ∑ j, D i j * kernel p i j := by
    simp only [hD,kernel,mul_add,sum_add_distrib]
  have hs : (∑ p, Complex.normSq (hat a p) * (Q (ar p) + Q (ai p))) =
      V * (∑ t, Q (translate t a)) := by
    simp only [ht]
    simp only [hD,mul_sum]
    rw [sum3]
    conv_rhs => rw [sum3]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    calc
      _ = D i j * (∑ p, Complex.normSq (hat a p) * kernel p i j) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => mul_left_comm ..
      _ = _ := by rw [corr_orth,← mul_sum,← mul_sum]; unfold V; ring
  simp only [channel,← mul_div_assoc,← sum_div,hs]
  change _ = 4 * (V * _) / (4*V)
  field_simp

def reflectWeight (d : Bool) (a : Vertex n → ℝ) (p : Mode n) :=
  (Complex.normSq (hat (a+shadow (cut d 0) a) p) -
   Complex.normSq (hat (a-shadow (cut d 0) a) p))/4

theorem wall_sum {d : Bool} {k : ℕ} {a : Vertex n → ℝ} (ha : InStrip d 0 k a)
    (h : Quadratic Q) {r : ℝ}
    (hw : ∀ (c : Coord n) (b : Vertex n → ℝ), InStrip d c k b →
      0 ≤ r * (Q (b + shadow (cut d c) b) - Q (b - shadow (cut d c) b))) :
    0 ≤ r * ∑ p, reflectWeight d a p * channel Q p := by
  have he (t : Vertex n) : 0 ≤ r * (Q (translate t (a+shadow (cut d 0) a)) -
      Q (translate t (a-shadow (cut d 0) a))) := by
    have h₁ := hw _ _ (translate_strip ha t)
    rw [translated_shadow] at h₁
    exact h₁
  have hh := sum_nonneg (s:=univ) (fun i _ => he i)
  rw [← mul_sum,sum_sub_distrib,parseval h,parseval h] at hh
  simp only [reflectWeight,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib]
  linarith only [hh]

end Bilayer.Pole
