module

public import Bilayer.Twelve.SlabImage0
public import Bilayer.Twelve.SlabImage1
public import Bilayer.Twelve.SlabImage2
public import Bilayer.Twelve.SlabImage3
public import Bilayer.Twelve.SlabImage4
public import Bilayer.Twelve.SlabImage5
public import Bilayer.Twelve.SlabImage6
public import Bilayer.Twelve.SlabImage7
public import Bilayer.Twelve.SlabImage8
public import Bilayer.Twelve.SlabImage9
public import Bilayer.Twelve.SlabImage10
public import Bilayer.Twelve.SlabImage11
public import Bilayer.Twelve.SlabImage12
public import Bilayer.Twelve.SlabImage13
public import Bilayer.Twelve.SlabImage14
public import Bilayer.Twelve.SlabImage15
public import Bilayer.Twelve.SlabDeck

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.Slab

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
  test map7.size (Route.cost (mix masks c)) (weightedImage map7.size full7 c) (f 7) ∧
  test map8.size (Route.cost (mix masks c)) (weightedImage map8.size full8 c) (f 8) ∧
  test map9.size (Route.cost (mix masks c)) (weightedImage map9.size full9 c) (f 9) ∧
  test map10.size (Route.cost (mix masks c)) (weightedImage map10.size full10 c) (f 10) ∧
  test map11.size (Route.cost (mix masks c)) (weightedImage map11.size full11 c) (f 11) ∧
  test map12.size (Route.cost (mix masks c)) (weightedImage map12.size full12 c) (f 12) ∧
  test map13.size (Route.cost (mix masks c)) (weightedImage map13.size full13 c) (f 13) ∧
  test map14.size (Route.cost (mix masks c)) (weightedImage map14.size full14 c) (f 14) ∧
  test map15.size (Route.cost (mix masks c)) (weightedImage map15.size full15 c) (f 15)

theorem colors {c : List ℤ} {f : ℕ → Factor} (h : Ready c f) :
    AllColors true (mix masks c) := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  rintro (_|_) (_|_) (_|_) <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals rintro (_|_)
  · exact certified ready0 checked0 h0
  · exact certified ready8 checked8 h8
  · exact certified ready4 checked4 h4
  · exact certified ready12 checked12 h12
  · exact certified ready2 checked2 h2
  · exact certified ready10 checked10 h10
  · exact certified ready6 checked6 h6
  · exact certified ready14 checked14 h14
  · exact certified ready1 checked1 h1
  · exact certified ready9 checked9 h9
  · exact certified ready5 checked5 h5
  · exact certified ready13 checked13 h13
  · exact certified ready3 checked3 h3
  · exact certified ready11 checked11 h11
  · exact certified ready7 checked7 h7
  · exact certified ready15 checked15 h15

theorem positive {c : List ℤ} {f : ℕ → Factor} (h : Ready c f)
    {n : ℕ} {g : ℝ} {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear deck c) :=
  linear_nonneg deck_eq (colors h) hn hu

end Bilayer.Block.Twelve.Slab
