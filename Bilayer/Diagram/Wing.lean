module

public import Bilayer.Diagram.Batch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # The actual single and joint components at a horizontal bond -/

def roots (c : Chart) (p : Cell) (w : Net) : List Net :=
  (rooted p w ++ rooted p (relabel Prod.swap w)).map (small c)
def marked (c : Chart) (p : Cell) (T : Batch) : Batch :=
  T.flatMap fun e => (roots c p e.2).map (fun w => (e.1,w))

def outside (p : Cell) (T : Batch) : Batch :=
  T.filter (fun e => decide (p ∉ ends e.2))
def inside (p : Cell) (T : Batch) : Batch :=
  T.filter (fun e => decide (p ∈ ends e.2))

variable {n : ℕ} {z : ℝ} {c : Chart} {T U : Batch} {r : Cell}

theorem roots_exact (hc : c.Fits n) (hz : 0 < z) (p : Cell) (w : Net) (a : ℤ) :
    read n z ((roots c p w).map (fun v => (a,v))) =
      (a:ℂ) • hit (wrap n p) (summed n z w) := by
  rw [hit_summed hz, Fintype.sum_bool,add_comm]
  simp only [read,roots,List.map_map,comp_def,small_local hc,List.map_append,
    List.sum_append,smul_add,List.smul_sum,face,Bool.false_eq_true,ite_false,ite_true]

theorem marked_exact (hc : c.Fits n) (hz : 0 < z) (p : Cell) (T : Batch) :
    read n z (marked c p T) = hit (wrap n p) (copies n (read n z T)) := by
  induction T with
  | nil => simp [marked]
  | cons e T ih =>
    rw [marked,List.flatMap_cons,← marked,read_append,roots_exact hc hz,ih,read_cons,
      map_add,map_smul,map_add,map_smul]; rfl

def compareSites (c : Chart) (n : ℕ) (r : Cell) :=
  ∀ a, safe c a → (wrap n a = wrap n r ↔ a = r)

theorem split_mark (h : compareSites c n r) (hv : usable c T) (z : ℝ) :
    read n z (outside r T) = away (wrap n r) (read n z T) ∧
    read n z (inside r T) = hit (wrap n r) (read n z T) := by
  induction T with
  | nil => simp [inside,outside]
  | cons e T ih =>
    simp only [usable,List.all_cons,Bool.and_eq_true] at hv
    obtain ⟨h₀,h₁⟩ := ih hv.2
    simp only [inside,outside,List.filter_cons]
    by_cases hm : r ∈ ends e.2
    · have he : Filled (wrap n r) (localNet n z e.2) := weave_filled _ _ hm
      unfold Filled at he
      simp only [hm,not_true_eq_false,decide_false,decide_true,ite_true,Bool.false_eq_true,ite_false,
        read_cons,map_add,map_smul,he,away_eq,sub_self,smul_zero]
      rw [← inside,← outside,h₀,h₁,away_eq]; constructor <;> abel
    have he : Clear (wrap n r) (localNet n z e.2) := weave_clear _ fun a ha hn =>
      hm ((h a (ok_iff.mp hv.1 a ha)).mp hn.symm ▸ ha)
    unfold Clear at he
    simp only [hm,not_false_eq_true,decide_false,decide_true,ite_true,Bool.false_eq_true,ite_false,
      read_cons,map_add,map_smul,he,away_eq,sub_zero,smul_zero]
    rw [← inside,← outside,h₀,h₁,away_eq]; constructor <;> abel

end Bilayer.Triplet.Cluster.Diagram
