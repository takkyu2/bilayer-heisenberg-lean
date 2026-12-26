module

public import Bilayer.Flips.Four
public import Bilayer.Dynamic.Linear

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}

def sideSign (x y : Addr) : ℤ := if x.2 = y.2 then 1 else -1

variable {x y a b : Addr} {v : Wave (box n g)}

theorem side_eq (g : ℝ) (p : Pose n) (x y : Addr) :
    @η (box n g) (view p x) (view p y) = ↑(sideSign x y) := by
  simp only [η,view,place,orient,sideSign]
  cases p.2.2 <;> cases x.2 <;> cases y.2 <;> norm_num [spin]

theorem simple (hg : 0 ≤ g) (hv : Ground (box n g) v) (x y : Addr) :
    0 ≤ (sideSign x y:ℝ) * S v x y := by
  rw [S,mul_expect]
  exact expect_nonneg fun p _ => by rw [← side_eq g p]; exact first hg hv _ _

theorem averaged (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (hx : Near x) (hy : Near y) (ha : Near a) (hb : Near b)
    (hxy : x ≠ y) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    0 ≤ (sideSign x y:ℝ) * sideSign a b *
      (3 * F v x y a b + 3 * F v x a y b - 2 * F v x b y a) := by
  simp only [F,mul_expect,← expect_add_distrib,← expect_sub_distrib]
  refine expect_nonneg fun p _ => ?_
  rw [← side_eq g p,← side_eq g p]
  exact crossed hg hv (mt (inj_site g hn hx hy p).mp hxy)
    (mt (inj_site g hn hy ha p).mp hya) (mt (inj_site g hn hy hb p).mp hyb)
    (mt (inj_site g hn ha hb p).mp hab)

theorem average_pair (hn : 12 < side n) (hg : 0 ≤ g) (hv : Ground (box n g) v)
    (x : Addr) (hy : Near y) (ha : Near a) (hb : Near b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    |4 * F v x y a b - F v x a y b - F v x b y a| ≤
      10 * (sideSign x y : ℝ) * S v x y := by
  simp only [F,S,mul_expect,← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le_expect (fun p _ => ?_))
  rw [← side_eq g p]
  exact controlled hg hv (mt (inj_site g hn hy ha p).mp hya)
    (mt (inj_site g hn hy hb p).mp hyb) (mt (inj_site g hn ha hb p).mp hab)

end Bilayer.Dynamic.Flips
