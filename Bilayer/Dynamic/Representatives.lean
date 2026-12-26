module

public import Bilayer.Dynamic.Labels

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Permutations of two bonds -/

def lower (a b : ℕ) := if a ≤ b then a else b
def bothKeys (i j k l : Addr) :=
  lower (lower (frameKey i j k l) (frameKey i j l k))
    (lower (frameKey j i k l) (frameKey j i l k))

def jointKey (i j k l : Addr) :=
  lower (bothKeys i j k l) (bothKeys k l i j)

variable {u : Wave (box n g)}

theorem obs_lower {a b : ℕ} {r : ℝ} (ha : obs u a = r) (hb : obs u b = r) :
    obs u (lower a b) = r := by
  unfold lower
  split <;> assumption

theorem obs_both (u : Wave (box n g)) (i j k l : Addr) :
    obs u (bothKeys i j k l) = F u i j k l := by
  refine obs_lower (obs_lower (obs_frame _ _ _ _ _) ?_) (obs_lower ?_ ?_)
  · rw [obs_frame,F_right u i]
  · rw [obs_frame,F_left u j]
  · rw [obs_frame,F_left u j,F_right u i]

theorem obs_joint (u : Wave (box n g)) (i j k l : Addr) :
    obs u (jointKey i j k l) = F u i j k l :=
  obs_lower (obs_both _ _ _ _ _) ((obs_both _ _ _ _ _).trans (F_comm _ _ _ _ _))

end Bilayer.Dynamic
