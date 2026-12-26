module

public import Bilayer.Remesh.Base
public import Bilayer.Remesh.Scale

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

def mix (d : ℝ) (w r : Law) := (1-d) • w + d • r

theorem mix_apply (d : ℝ) (w r : Law) (f : ℝ → ℝ) :
    mix d w r f = (1-d)*w f + d*r f := rfl

theorem controls_mix {r : Law} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hw : Controls w) (hr : Controls r) : Controls (mix d w r) := by
  have h {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : (1-d)*a + d*b ≤ c := by
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd'),
      mul_le_mul_of_nonneg_left hb hd]
  refine ⟨⟨h hw.first hr.first,h hw.third hr.third,h hw.fifth hr.fifth⟩,?_⟩
  intro f hf
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd') (hw.pos hf)) (mul_nonneg hd (hr.pos hf))

def drift (d : ℝ) (M : Moments) (u x y : ℝ) (k : ℕ) :=
  (1-d) * (expand M k x y - expand M k (u*x) (u*y)) / d

def correction (d : ℝ) (M : Moments) (u x y : ℝ) : Law :=
  three (drift d M u x y 1) (drift d M u x y 3) (drift d M u x y 5)

def Small (d : ℝ) (M : Moments) (u x y : ℝ) :=
  ∀ k ∈ ({1,3,5} : Finset ℕ), |drift d M u x y k| ≤ 1/1000

theorem small_valid (h : Small d M u x y) :
    Controls (correction d M u x y) ∧ Capped (correction d M u x y) (1/32) ∧
    correction d M u x y 1 ≤ 1 :=
  valid_three (h _ (by simp)) (h _ (by simp)) (h _ (by simp))

theorem replace_sound (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ht : u ∈ Set.Icc (0:ℝ) 1) (hd : 0 < d) (hd' : d ≤ 1/2) (hu : 1-d/8 ≤ u)
    (hs : Small d M u x y) (hw : Sound M 1 (u*x) (u*y) w) :
    Sound (interpolated d M) 1 x y (mix d w (correction d M u x y)) := by
  obtain ⟨hr,hr',_⟩ := small_valid hs
  have hw' := controls_mix hd.le (by linarith) hw.toControls hr
  have h (k : ℕ) (he : w (fun z => z^k) = expand M k (u*x) (u*y))
      (hc : correction d M u x y (fun z => z^k) = baseMoment k + drift d M u x y k) :
      mix d w (correction d M u x y) (fun z => z^k) = expand (interpolated d M) k x y := by
    rw [mix_apply,he,hc,expand_interp,drift]
    field_simp
    ring
  have hc := moments_three (drift d M u x y 1) (drift d M u x y 3) (drift d M u x y 5)
  refine ⟨hw',hw.cost,hx,hy,?_,h _ hw.one hc.1,h _ hw.three hc.2.1,h _ hw.five hc.2.2⟩
  intro hp
  have hp' : 0 < max (u*x) (u*y) := by
    rw [← mul_max_of_nonneg _ _ ht.1]
    exact mul_pos (by linarith) hp
  refine ⟨fun h' => hw'.mono h',fun b => ?_⟩
  rw [mix_apply]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((hw.cap hp').inv b) (by linarith : 0 ≤ 1-d))
    (mul_le_mul_of_nonneg_left (hr'.inv b) hd.le)).trans (room hx hy ht hp hd hd' hu)

end Bilayer.Remesh
