module

public import Bilayer.Twelve.FlatImage0
public import Bilayer.Twelve.FlatImage1
public import Bilayer.Twelve.FlatImage2
public import Bilayer.Twelve.FlatImage3
public import Bilayer.Twelve.FlatImage4
public import Bilayer.Twelve.FlatImage5
public import Bilayer.Twelve.FlatImage6
public import Bilayer.Twelve.FlatImage7
public import Bilayer.Twelve.FlatDeck

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.Flat

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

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
    AllColors false (mix masks c) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rintro (_|_) (_|_) (_|_) <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact certified ready0 checked0 h0
  · exact certified ready4 checked4 h4
  · exact certified ready2 checked2 h2
  · exact certified ready6 checked6 h6
  · exact certified ready1 checked1 h1
  · exact certified ready5 checked5 h5
  · exact certified ready3 checked3 h3
  · exact certified ready7 checked7 h7

theorem positive {c : List ℤ} {f : ℕ → Factor} (h : Ready c f)
    {n : ℕ} {g : ℝ} {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear deck c) :=
  linear_nonneg deck_eq (colors h) hn hu

end Bilayer.Block.Twelve.Flat
