module

public import Bilayer.Block.Check
public import Bilayer.Block.Patterns
public import Bilayer.Block.Exchange0
public import Bilayer.Block.Exchange1
public import Bilayer.Block.Exchange2
public import Bilayer.Block.Exchange3
public import Bilayer.Block.Exchange4
public import Bilayer.Block.Exchange5
public import Bilayer.Block.Exchange6
public import Bilayer.Block.Exchange7

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # An eight-block certificate for a local correlation inequality -/

namespace Exchange

def Valid (c : List ℤ) (f : ℕ → Factor) : Prop :=
  test map0.size (Route.cost (mix letters c)) (weightedImage map0.size images0 c) (f 0) ∧
  test map1.size (Route.cost (mix letters c)) (weightedImage map1.size images1 c) (f 1) ∧
  test map2.size (Route.cost (mix letters c)) (weightedImage map2.size images2 c) (f 2) ∧
  test map3.size (Route.cost (mix letters c)) (weightedImage map3.size images3 c) (f 3) ∧
  test map4.size (Route.cost (mix letters c)) (weightedImage map4.size images4 c) (f 4) ∧
  test map5.size (Route.cost (mix letters c)) (weightedImage map5.size images5 c) (f 5) ∧
  test map6.size (Route.cost (mix letters c)) (weightedImage map6.size images6 c) (f 6) ∧
  test map7.size (Route.cost (mix letters c)) (weightedImage map7.size images7 c) (f 7)

theorem valid_color {c : List ℤ} {f : ℕ → Factor} (h : Valid c f) :
    ∀ d, AtColor (mix letters c) d := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rintro ⟨_|_,_|_,_|_⟩
  · exact certified ready0 bank0 h0
  · exact certified ready4 bank4 h4
  · exact certified ready2 bank2 h2
  · exact certified ready6 bank6 h6
  · exact certified ready1 bank1 h1
  · exact certified ready5 bank5 h5
  · exact certified ready3 bank3 h3
  · exact certified ready7 bank7 h7

theorem patch_nonneg {a : Chart Pin} {X : List Lin} {c : List ℤ} {f : ℕ → Factor}
    (hx : columns a letters = X) (h : Valid c f)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (linear X c) :=
  linear_nonneg hx (valid_color h) hn hu

def pairOf (armC starC : List ℤ) : Lin :=
  Lin.compact (linear armList armC ++ linear starList starC)

theorem pair_nonneg {armC starC : List ℤ} {fa fs : ℕ → Factor}
    (ha : Valid armC fa) (hs : Valid starC fs)
    {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1) :
    0 ≤ Lin.val u (pairOf armC starC) := by
  rw [pairOf,Lin.val_compact,Lin.val_append]
  exact add_nonneg (patch_nonneg armReady ha hn hu) (patch_nonneg starReady hs hn hu)

end Exchange
end Bilayer.Block
