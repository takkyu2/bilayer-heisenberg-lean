module

public import Bilayer.Six.Gram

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

def moved (x : Addr) (r : Arm) : Arm :=
  { r with a := join x r.a, b := join x r.b, c := join x r.c }

def treeAt (x : Addr) := tree.map (moved x)

theorem moved_bundle (x : Addr) (p : Pose n) (A : List Arm) :
    bundle u p (A.map (moved x)) = bundle u (reroot x p) A := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    simp only [List.map_cons,bundle_cons,ih,moved,Arm.spin,Arm.weight,view_join]

theorem treeAt_eq (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (x : Addr) (p : Pose n) :
    bundle u p (treeAt x) = ((12:ℝ):ℂ) • L u (L u (X (view p x) u)) := by
  rw [treeAt,moved_bundle,read_tree hn hg hu]
  rfl

def short (x : Addr) :=
  decide (|x.1.1| ≤ 2 ∧ |x.1.2| ≤ 2)

theorem tree_radius : tree.all (fun r => short r.a && short r.b && short r.c) := by
  decide +kernel

theorem in_tree (hx : Close 4 a) : inside (treeAt a) := by
  rw [inside,treeAt,List.all_map,List.all_eq_true]
  have h (x : Addr) (h : short x) : Near (join a x) := by
    simp [short,Close,Near,Pauli.Patch.Inside,join,abs_le] at h hx ⊢
    omega
  intro r hr
  have hr' := List.all_eq_true.mp tree_radius r hr
  simp only [Bool.and_eq_true] at hr'
  simp only [Function.comp_apply,fits,moved,Bool.and_eq_true,Lin.near_eq]
  exact ⟨⟨h _ hr'.1.1,h _ hr'.1.2⟩,h _ hr'.2⟩

def row4 (x : Addr) : Lin := gram (treeAt x) tree

theorem tree_inside : inside tree := by decide +kernel

/-- Here the point may be in the opposite layer. No assumption on the
six-site correlations or interlayer factorization is used. -/
theorem around_four_at (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 4 a) : val u (row4 a) = 1728 * around u 4 a := by
  rw [row4,gram_val hn hg hu (in_tree hx) tree_inside,around,mul_expect]
  refine expect_congr rfl fun p _ => ?_
  erw [treeAt_eq hn hg hu,read_tree hn hg hu,scale_left,prodR_scale,data_four]
  ring

end Bilayer.Dynamic.Six
