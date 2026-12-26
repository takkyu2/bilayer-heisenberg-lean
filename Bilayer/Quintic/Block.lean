module

public import Bilayer.Quintic.Extra
public import Bilayer.Signal.Knot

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


/-! # The enlarged set of exchanges on the two ten-spin patches -/

open Block Block.Exchange

def Ready (c : List ℤ) (f : ℕ → Factor) : Prop :=
  test map0.size (Route.cost (mix signs c)) (weightedImage map0.size longer0 c) (f 0) ∧
  test map1.size (Route.cost (mix signs c)) (weightedImage map1.size longer1 c) (f 1) ∧
  test map2.size (Route.cost (mix signs c)) (weightedImage map2.size longer2 c) (f 2) ∧
  test map3.size (Route.cost (mix signs c)) (weightedImage map3.size longer3 c) (f 3) ∧
  test map4.size (Route.cost (mix signs c)) (weightedImage map4.size longer4 c) (f 4) ∧
  test map5.size (Route.cost (mix signs c)) (weightedImage map5.size longer5 c) (f 5) ∧
  test map6.size (Route.cost (mix signs c)) (weightedImage map6.size longer6 c) (f 6) ∧
  test map7.size (Route.cost (mix signs c)) (weightedImage map7.size longer7 c) (f 7)

theorem colors {c : List ℤ} {f : ℕ → Factor} (h : Ready c f) :
    ∀ d, AtColor (mix signs c) d := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rintro ⟨_|_,_|_,_|_⟩
  · exact certified ready0 joined0 h0
  · exact certified ready4 joined4 h4
  · exact certified ready2 joined2 h2
  · exact certified ready6 joined6 h6
  · exact certified ready1 joined1 h1
  · exact certified ready5 joined5 h5
  · exact certified ready3 joined3 h3
  · exact certified ready7 joined7 h7

theorem chart_nonneg {a : Chart Pin} {X : List Lin} {c : List ℤ} {f : ℕ → Factor}
    (hx : columns a signs = X) (h : Ready c f)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear X c) :=
  linear_nonneg hx (colors h) hn hu

def paired (armC starC : List ℤ) : Lin :=
  Lin.compact (linear armAll armC ++ linear starAll starC)

theorem both_nonneg {armC starC : List ℤ} {fa fs : ℕ → Factor}
    (ha : Ready armC fa) (hs : Ready starC fs)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (paired armC starC) := by
  rw [paired,Lin.val_compact,Lin.val_append]
  exact add_nonneg (chart_nonneg armDone ha hn hu) (chart_nonneg starDone hs hn hu)

theorem positive_pair {c d : List ℤ} {f k : ℕ → Factor}
    (hc : Ready c f) (hd : Ready d k) : Positive (paired c d) :=
  fun hn hu => both_nonneg hc hd hn hu

end Bilayer.Quintic
