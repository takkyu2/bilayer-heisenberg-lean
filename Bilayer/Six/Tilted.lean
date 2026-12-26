module

public import Bilayer.Six.Total

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-- Moving both triples together keeps the central vertices within distance
five of the origin throughout the support of the fifth moment. -/
def tilt (x : Addr) : Addr := ((-x.1.1/2,-x.1.2/2),false)

theorem tilting (hx : Close 6 a) : Close 3 (tilt a) ∧ Close 3 (join (tilt a) a) := by
  simp [Close,Pauli.Patch.Inside,tilt,join,abs_le] at hx ⊢
  omega

theorem core_tree (hx : Close 3 a) : core (treeAt a) := by
  rw [core,treeAt,List.all_map,List.all_eq_true]
  have h (x : Addr) (h : short x) : innerSite (join a x) := by
    simp [short,Close,innerSite,Pauli.Patch.Inside,join,abs_le] at h hx ⊢
    omega
  intro r hr
  have hr' := List.all_eq_true.mp tree_radius r hr
  simp only [Bool.and_eq_true] at hr'
  simp only [Function.comp_apply,central,moved,Bool.and_eq_true]
  exact ⟨⟨h _ hr'.1.1,h _ hr'.1.2⟩,h _ hr'.2⟩

theorem cost_shift (u : Wave (box n g)) (t a : Addr) :
    (𝔼 p, cost u p (treeAt (join t a)) (treeAt t)) =
      𝔼 p, cost u p (treeAt a) tree := by
  refine Fintype.expect_equiv (reroot t) _ _ fun p => ?_
  have h : treeAt (join t a) = (treeAt a).map (moved t) := by
    simp only [treeAt,List.map_map]
    congr 1
    funext r
    simp only [Function.comp_apply,moved,join_assoc]
  rw [cost,cost,h,moved_bundle,show treeAt t = tree.map (moved t) from rfl,moved_bundle]

theorem around_five_at (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) :
    total g (price u) (treeAt (join (tilt a) a)) (treeAt (tilt a)) =
      3456 * around u 5 a := by
  rw [energy_total hn hg hu _ (core_tree (tilting hx).1),cost_shift,cost_avg hn hg hu]
  ring

theorem around_five_flip (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) :
    total g (price u) (treeAt (tilt a)) (treeAt (join (tilt a) a)) =
      3456 * around u 5 a := by
  rw [stationary hn hg hu (core_tree (tilting hx).1) (core_tree (tilting hx).2),
    around_five_at hn hg hu hx]

end Bilayer.Dynamic.Six
