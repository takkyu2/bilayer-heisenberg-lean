module

public import Bilayer.Remesh.Screen

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

theorem lite_mix (w r : Law) (x y d u : ℝ) (hu : 0 < u) (k : Slot) :
    lite x y (mix d w r) k = (1-d)*lite (u*x) (u*y) w k + d * lite x y r k := by
  simp only [lite,erased,mul_eq_zero,hu.ne',false_or]
  split
  · split <;> simp [mix_apply]
  exact mix_apply ..

theorem ref_bound (hw : Controls w) (hm : w 1 ≤ 1) :
    ∀ k : Slot, 0 ≤ lite x y w k ∧ lite x y w k ≤ 6000000 := by
  intro k
  unfold lite
  split
  · rw [erased]
    split
    · norm_num
    exact ⟨hw.pos (fun _ _ => zero_le_one),hm.trans (by norm_num)⟩
  · rename_i h
    exact ⟨hw.pos (channel_pos _),hw.channel_cap h⟩

theorem fee_lower {C : Chart} (hw : Controls w) (hm : w 1 ≤ 1) (x y : ℝ) :
    -(42000000 * bound C) ≤ offPeak (screen (program C) x y) x y w := by
  have h (k : Slot) : -(6000000 * bound C) ≤ screen (program C) x y k * lite x y w k := by
    obtain ⟨ha,hb⟩ := ref_bound (x:=x) (y:=y) hw hm k
    linarith only [mul_le_mul_of_nonneg_left hb (bound_pos C).le,
      mul_le_mul_of_nonneg_right (abs_le.mp (screen_abs C x y k)).1 ha]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun k _ => h k)
  simp only [sum_const,card_univ,Slot,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith

theorem fee_change {C : Chart} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ≤ 1) (hw : Sound M 1 (u*x) (u*y) w) (hd : 0 < d)
    (ht : (1-u)*bound C ≤ d) :
    offPeak (screen (program C) (u*x) (u*y)) (u*x) (u*y) w -
      offPeak (screen (program C) x y) (u*x) (u*y) w ≤
      d*(30/max (u*x) (u*y)+360000000) := by
  let t : Values := fun k =>
    (screen (program C) (u*x) (u*y) k - screen (program C) x y k) / d
  have h (k : Slot) : t k ≤ 10 := by
    unfold t
    rw [div_le_iff₀ hd]
    linarith only [ht,hd,(abs_le.mp (screen_change C k hx hy hu)).1]
  have he := mul_le_mul_of_nonneg_left (hw.simple h) hd.le
  refine le_trans (le_of_eq ?_) he
  rw [offPeak,offPeak,offPeak,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold t
  field_simp

def overhead (C : Chart) := 360000000 + 42000000 * bound C

theorem overhead_pos (C : Chart) : 0 < overhead C := by
  have h := bound_pos C
  unfold overhead
  positivity

theorem fee_mix {C : Chart} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 0 < u) (hw : Sound M 1 (u*x) (u*y) w)
    (hd : 0 < d) (hd' : d ≤ 1/2) (ht : (1-u)*bound C ≤ d) (hs : Small d M u x y) :
    (1-d)*offPeak (screen (program C) (u*x) (u*y)) (u*x) (u*y) w ≤
      offPeak (screen (program C) x y) x y (mix d w (correction d M u x y)) +
        d * (30/max (u*x) (u*y) + overhead C) := by
  have ha : 0 ≤ max (u*x) (u*y) := le_max_of_le_left (mul_nonneg hp.le hx.1)
  have hb : 0 ≤ d^2*(30/max (u*x) (u*y)+360000000) := by positivity
  obtain ⟨h₁,_,h₂⟩ := small_valid hs
  have h := fee_lower (C:=C) h₁ h₂ x y
  have he := mul_le_mul_of_nonneg_left (fee_change hx hy hu.2 hw hd ht)
    (by linarith : 0 ≤ 1-d)
  have eq (r : Law) (Z : Values) :
      offPeak Z x y (mix d w r) = (1-d)*offPeak Z (u*x) (u*y) w + d*offPeak Z x y r := by
    simp only [offPeak,lite_mix _ _ _ _ _ _ hp,mul_add,mul_sum,sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [eq,overhead]
  linarith only [he,hb,mul_le_mul_of_nonneg_left h hd.le]

end Bilayer.Remesh
