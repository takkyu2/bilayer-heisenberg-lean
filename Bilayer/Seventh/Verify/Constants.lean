module

public import Bilayer.Seventh.Verify.Rule
public import Bilayer.Seventh.Square

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Long


/-- The sparse-direction radius, the minimum contact fraction outside
    and the gap objective. R and the entire centre remain untouched. -/
def innerR : ℝ := 48/1000
def fraction : ℝ := 433/2000
def contactV : ℝ := 45192/10000
def contactL : ℝ := 7827/10000
def sharp : ℝ := 939/200
def largeP : ℝ := 49650/10000
def otherP : ℝ := 4900/1000

def axis (w : ℝ) := innerR + (R-innerR)*w/(fraction*R)
def slope (w : ℝ) := if w ≤ fraction*R then axis w else R

def mixed (u r w : ℝ) (d : ℕ) :=
  Marker.debit Q u p a b gain d + 4*Marker.debit Q u p (a+(1/2)*(r-w)) (b+(1/2)*w) gain d +
    Marker.debit Q u p (a+(r-w)) (b+w) gain d

def tag (d : ℕ) : ℝ :=
  if d = 1 then largeP else if d ≤ 2 then otherP else Marker.shared G sharp d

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

end Long

end Bilayer.Triplet.Cluster.Stamp
