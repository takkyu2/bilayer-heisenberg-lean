module

public import Bilayer.Slices.Clean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted


/-! # Order lists with highly repeated nonzero words using a larger pivot budget -/

def fullRank (T : Rows) : Rows :=
  (arrange Prod.fst T.length (T.map fun e =>
    ((stamp e.2 * 2654435761) % 4294967291,e))).map Prod.snd

theorem fullRank_perm (T : Rows) : (fullRank T).Perm T := by
  unfold fullRank
  refine (List.Perm.map _ (arrange_perm _ _ _)).trans ?_
  simp [comp_def]

def deepGroup (T : Rows) :=
  ((fullRank T).foldl push []).filter fun e => decide (e.1 ≠ 0)

theorem value_deep (n : ℕ) (z : ℝ) (T : Rows) :
    value n z (deepGroup T) = value n z T := by
  rw [deepGroup,value_filter_zero,value_fold,show value n z [] = 0 from rfl,add_zero]
  exact (((fullRank_perm T).map castRow).map fun e => (e.1:ℂ) • localNet n z e.2).sum_eq

def deepShift (c : Chart) (h : List ℕ) (T : Rows) :=
  deepGroup (route c (keep T) (h.flatMap (digits 128)))

theorem deep_leaf {c : Chart} {B : List Rows} {T : Rows} (h : List ℕ)
    (he : eqRows (deepShift c h B.flatten) T) : Represents c B T := by
  rw [← (eqRows_iff _ _).mp he]
  intro n hc hs z hz
  rw [deepShift,value_deep,route_eq hc hs hz,keep_eq]

end Bilayer.Triplet.Cluster.Diagram.Slices
