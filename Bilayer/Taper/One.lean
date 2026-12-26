module

public import Bilayer.Taper.Interval

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic.Oriented
open Cert
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open Signal.Blend (move line_le)
open Signal.Signed (enough enough_ok)

variable {n : ℕ} {g x y : ℝ} {u : Wave (box n g)}

variable {p q l r : ℤ}

/-! A single frequency majorant can extend an interval on the low-coupling side.
Both Bernstein endpoints then charge the same moving affine price. -/
variable {B : Knot} {e t j : ℕ}

def rightTest (p q : ℤ) (B : Knot) (l r : ℤ) (e t j : ℕ) : Prop :=
  0 < l ∧ l < r ∧ B.ref ≤ r ∧
    coneTest true p q l r (Signal.Blend.line B l r 1000 e t j) (Signal.Blend.line B l r 1000 e t j)

theorem right_interval
    (lower : ∀ {g : ℝ}, 0 ≤ g →
      ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u →
        (e:ℝ)/10^8 + g*((t:ℝ)/10^8) < binding u)
    (hb : B.Holds)
    (h : rightTest p q B l r e t j) (hl : (l:ℝ)/1000 ≤ g) (hr : g ≤ (r:ℝ)/1000)
    (hv : sector true p q (1000*g-l) (r-1000*g))
    {ω : State} (hω : Bulk g ω) : (j:ℝ)/100000000 ≤ bragg ω := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hr' : (l:ℝ) < r := by exact_mod_cast h.2.1
  have hg : 0 ≤ g := by linarith
  have hu : (B.ref:ℝ) ≤ r := by exact_mod_cast h.2.2.1
  let a := 1+((r:ℝ)-1000*g)/l
  obtain ⟨h₁,h₂⟩ := move (r:=(r:ℝ)) (g:=g) hl' (by linarith) (by linarith)
  apply bragg_of_peak hω
  have hB := hb.2.2 g a hg h₁ (hu.trans h₂)
  let x := (1000*g-l)/(r-l:ℝ)
  let y := (r-1000*g)/(r-l:ℝ)
  have hp := sub_pos.mpr hr'
  have hx : 0 ≤ x := div_nonneg (by linarith) hp.le
  have hy : 0 ≤ y := div_nonneg (by linarith) hp.le
  have hs : y+x = 1 := by unfold x y; field_simp; ring
  have eq : 1000*g = l*y+r*x := by unfold x y; field_simp; ring
  filter_upwards [hB,lower hg,large_side 12] with n hB hF hn
  intro u h₀
  have he : (e:ℝ)/100000000 + (t:ℝ)/100000000 * g ≤ binding u := by
    apply le_trans _ (hF _ h₀).le
    exact le_of_eq (by ring)
  have hp' : sector true p q x y := by
    simpa only [sector,↓reduceIte,x,y,← mul_div_assoc,
      div_le_div_iff_of_pos_right hp] using hv
  have hm := coneTest_ok hn hg h₀ hx hy hs eq hp' h.2.2.2
  rw [← add_mul,hs,one_mul] at hm
  have hz := hm.trans (line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀))
  have hb' := hb.1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (by positivity))

end Bilayer.Quintic.Oriented
