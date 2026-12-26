module

public import Bilayer.Below.Four.Rule
public import Bilayer.Seventh.Square

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace InnerFour
open Interior


/-- The sparse-direction radius, the minimum contact fraction outside
    and the gap objective. R and the entire centre remain untouched. -/
def innerR : ℝ := 602/10000
def fraction : ℝ := 2275/10000
def contactV : ℝ := 44760/10000
def contactL : ℝ := 69176/100000
def sharp : ℝ := 939/200
def largeP : ℝ := 49000/10000
def otherP : ℝ := 4833/1000

def axis (w : ℝ) := innerR + (R-innerR)*w/(fraction*R)
def slope (w : ℝ) := if w ≤ fraction*R then axis w else R

def mixed (u r w : ℝ) (d : ℕ) :=
  Side.budget z₀ u p a b r w gain d

/-- At degree four use the lower bound on the actual coupling from the radial estimate. -/
def tag (u : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then largeP else if d ≤ 2 then otherP else
    if d = 4 then Marker.shared (G+1/8-u) sharp d else Marker.shared (49752/10000) sharp d

theorem slope_le {w : ℝ} : slope w ≤ R := by
  unfold slope axis fraction innerR R
  split <;> (ring_nf at *; linarith)

theorem slope_bound {r w : ℝ} (hw : 0 ≤ w) (hr : r ≤ R)
    (hc : innerR < r → fraction*r < w) : r ≤ slope w := by
  unfold slope axis
  split
  · by_cases h : innerR < r
    · have := hc h
      unfold fraction innerR R at *
      (ring_nf at *; linarith)
    unfold fraction innerR R at *
    (ring_nf at *; linarith)
  exact hr

end InnerFour

end Bilayer.Triplet.Cluster.Stamp
