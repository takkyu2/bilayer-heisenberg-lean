module

public import Bilayer.Wide.Action0
public import Bilayer.Wide.Action1
public import Bilayer.Wide.Action2
public import Bilayer.Wide.Action3
public import Bilayer.Wide.Action4
public import Bilayer.Wide.Action5
public import Bilayer.Wide.Action6
public import Bilayer.Wide.Action7
public import Bilayer.Wide.Arm
public import Bilayer.Wide.Star
public import Bilayer.Wide.Plane
public import Bilayer.Signal.Knot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Wide
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The enlarged set of exchanges on the three ten-spin patches -/

open Block Block.Exchange

def Ready (c : List ℤ) (f : ℕ → Factor) : Prop :=
  test map0.size (Route.cost (mix masks c)) (weightedImage map0.size full0 c) (f 0) ∧
  test map1.size (Route.cost (mix masks c)) (weightedImage map1.size full1 c) (f 1) ∧
  test map2.size (Route.cost (mix masks c)) (weightedImage map2.size full2 c) (f 2) ∧
  test map3.size (Route.cost (mix masks c)) (weightedImage map3.size full3 c) (f 3) ∧
  test map4.size (Route.cost (mix masks c)) (weightedImage map4.size full4 c) (f 4) ∧
  test map5.size (Route.cost (mix masks c)) (weightedImage map5.size full5 c) (f 5) ∧
  test map6.size (Route.cost (mix masks c)) (weightedImage map6.size full6 c) (f 6) ∧
  test map7.size (Route.cost (mix masks c)) (weightedImage map7.size full7 c) (f 7)

theorem colors {c : List ℤ} {f : ℕ → Factor} (h : Ready c f) :
    ∀ d, AtColor (mix masks c) d := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rintro ⟨_|_,_|_,_|_⟩
  · exact certified ready0 checked0 h0
  · exact certified ready4 checked4 h4
  · exact certified ready2 checked2 h2
  · exact certified ready6 checked6 h6
  · exact certified ready1 checked1 h1
  · exact certified ready5 checked5 h5
  · exact certified ready3 checked3 h3
  · exact certified ready7 checked7 h7

theorem chart_nonneg {a : Chart Pin} {X : List Lin} {c : List ℤ} {f : ℕ → Factor}
    (hx : columns a masks = X) (h : Ready c f)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear X c) :=
  linear_nonneg hx (colors h) hn hu

def paired (deck : List Lin) (armC c : List ℤ) : Lin :=
  Lin.compact (linear armDeck armC ++ linear deck c)

theorem both_nonneg {a : Chart Pin} {X : List Lin} {armC c : List ℤ} {fa f : ℕ → Factor}
    (hx : columns a masks = X) (ha : Ready armC fa) (hs : Ready c f)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (paired X armC c) := by
  rw [paired,Lin.val_compact,Lin.val_append]
  exact add_nonneg (chart_nonneg armFull ha hn hu) (chart_nonneg hx hs hn hu)

theorem positive_pair {a : Chart Pin} {X : List Lin} {c d : List ℤ} {f k : ℕ → Factor}
    (hx : columns a masks = X) (hc : Ready c f) (hd : Ready d k) : Positive (paired X c d) :=
  fun hn hu => both_nonneg hx hc hd hn hu

def together (armC starC planeC : List ℤ) : Lin :=
  Lin.compact (paired starDeck armC starC ++ linear planeDeck planeC)

theorem positive_three {c d e : List ℤ} {f k m : ℕ → Factor}
    (hc : Ready c f) (hd : Ready d k) (he : Ready e m) : Positive (together c d e) := by
  intro n g u hn hu
  rw [together,Lin.val_compact,Lin.val_append]
  exact add_nonneg (both_nonneg starFull hc hd hn hu) (chart_nonneg planeFull he hn hu)

end Bilayer.Wide
