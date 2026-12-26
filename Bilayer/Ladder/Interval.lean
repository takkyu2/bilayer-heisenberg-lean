module

public import Bilayer.Quintic.Interval
public import Bilayer.Ladder.Transit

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


/-! # Using a strip trial in a fourth-moment interval -/

open Signal.Blend (line move line_le)

variable {A B : Knot} {l r : ℤ} {j : ℕ} {u : Wave (box n g)}

theorem ladder_interval {e t : ℕ}
    (lower : ∀ {g : ℝ}, 0 ≤ g →
      ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u →
        (e:ℝ)/10^8 + g*((t:ℝ)/10^8) < binding u)
    (ha : A.Holds) (hb : B.Holds)
    (h : fitsPair A B l r e t j) (hl : (l:ℝ)/1000 ≤ g) (hr : g ≤ (r:ℝ)/1000)
    {ω : State} (hω : Bulk g ω) : (j:ℝ)/100000000 ≤ bragg ω := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hr' : (l:ℝ) < r := by exact_mod_cast h.2.1
  have hg : 0 ≤ g := by linarith
  have ht : (A.ref:ℝ) ≤ l := by exact_mod_cast h.2.2.1
  have hu : (B.ref:ℝ) ≤ r := by exact_mod_cast h.2.2.2.1
  let a := 1+((r:ℝ)-1000*g)/l
  obtain ⟨h₁,h₂⟩ := move (r:=(r:ℝ)) (g:=g) hl' (by linarith) (by linarith)
  apply bragg_of_peak hω
  have hA := ha.2.2 g 1 hg le_rfl (by linarith)
  have hB := hb.2.2 g a hg h₁ (hu.trans h₂)
  let x := (1000*g-l)/(r-l:ℝ)
  let y := (r-1000*g)/(r-l:ℝ)
  have hp := sub_pos.mpr hr'
  have hx : 0 ≤ x := div_nonneg (by linarith) hp.le
  have hy : 0 ≤ y := div_nonneg (by linarith) hp.le
  have hs : y+x = 1 := by unfold x y; field_simp; ring
  have eq : 1000*g = l*y+r*x := by unfold x y; field_simp; ring
  filter_upwards [hA,hB,lower hg] with n hA hB hF
  intro u h₀
  have he : (e:ℝ)/100000000 + (t:ℝ)/100000000 * g ≤ binding u := by
    apply le_trans _ (hF _ h₀).le
    exact le_of_eq (by ring)
  apply solve h hx hy hs eq h₀.1 ha.1 hb.1
  · exact line_le 1 hl' (by norm_num) ha.2.1 he (hA u h₀)
  · exact line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀)

end Bilayer.Quintic
