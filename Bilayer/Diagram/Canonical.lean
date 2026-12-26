module

public import Bilayer.Diagram.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Equivalent representatives under translation and exchange of axes -/

def choose (w v : Net) := if serial w ≤ serial v then w else v
def rep (c : Chart) (w : Net) (a : Cell) :=
  tidy (small c (relabel (fun x => -a+x) w))

def anchor (w : Net) := match tidy w with
  | [] => (0:Cell)
  | p::_ => p.1

def relocate (c : Chart) (w : Net) :=
  let t := rep c w
  let v := t (anchor w)
  if c.periodic then (ends w).foldl (fun u a => choose u (t a)) v else v

def canonical (c : Chart) (w : Net) :=
  choose (relocate c w) (relocate c (relabel Prod.swap w))

def collect (c : Chart) (T : Batch) : Batch :=
  gather ((clean T).map fun e => (e.1,canonical c e.2))

variable {n : ℕ} {z : ℝ} {c : Chart} {w v : Net}

theorem choose_eq (h : summed n z w = summed n z v) :
    summed n z (choose w v) = summed n z w := by
  rw [choose]; split <;> simp [h]

theorem rep_eq (hc : c.Fits n) (hz : 0 < z) (w : Net) (a : Cell) :
    summed n z (rep c w a) = summed n z w := by
  unfold rep summed
  rw [tidy_local,small_local hc]
  exact summed_shift hz _ (-a) _

theorem relocate_eq (hc : c.Fits n) (hz : 0 < z) (w : Net) :
    summed n z (relocate c w) = summed n z w := by
  have h (l : List Cell) (v : Net) (hv : summed n z v = summed n z w) :
      summed n z (l.foldl (fun u a => choose u (rep c w a)) v) = summed n z w := by
    induction l generalizing v with
    | nil => exact hv
    | cons a l ih =>
      apply ih
      rw [choose_eq (hv.trans (rep_eq hc hz w a).symm),hv]
  unfold relocate; dsimp only
  split
  · exact h _ _ (rep_eq hc hz w _)
  exact rep_eq hc hz w _

theorem canonical_eq (hc : c.Fits n) (hz : 0 < z) (w : Net) :
    summed n z (canonical c w) = summed n z w := by
  have ha := relocate_eq hc hz w
  have hb := (relocate_eq hc hz (relabel Prod.swap w)).trans (summed_swap hz n w)
  exact (choose_eq (ha.trans hb.symm)).trans ha

theorem copies_collect (hc : c.Fits n) (hz : 0 < z) (T : Batch) :
    copies n (read n z (collect c T)) = copies n (read n z T) := by
  rw [collect,read_gather,← read_clean n z T]
  generalize clean T = U
  induction U with
  | nil => rfl
  | cons e T ih =>
    rw [List.map_cons,read_cons,read_cons,map_add,map_add,map_smul,map_smul,ih]
    have he := canonical_eq hc hz e.2
    unfold summed at he
    rw [he]

end Bilayer.Triplet.Cluster.Diagram
