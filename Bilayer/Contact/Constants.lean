module

public import Bilayer.Stamp.WindRule

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Wind


/-- The sparse-direction radius, the minimum contact fraction outside
    and the gap objective. R and the entire centre remain untouched. -/
def innerR : ℝ := 59/1000
def fraction : ℝ := 7/32
def contactV : ℝ := 4543/1000
def contactL : ℝ := 73/100
def sharp : ℝ := 939/200
def largeP : ℝ := 50195/10000
def otherP : ℝ := 4925/1000

def axis (w : ℝ) := innerR + (R-innerR)*w/(fraction*R)
def slope (w : ℝ) := if w ≤ fraction*R then axis w else R

def mixed (u r w : ℝ) (d : ℕ) :=
  Marker.debit Q u p a b gain d + 4*Marker.debit Q u p (a+(1/2)*(r-w)) (b+(1/2)*w) gain d +
    Marker.debit Q u p (a+(r-w)) (b+w) gain d

def tag (d : ℕ) : ℝ :=
  if d = 1 then largeP else if d ≤ 2 then otherP else Counted.charge G sharp 4 d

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

end Wind

end Bilayer.Triplet.Cluster.Stamp
