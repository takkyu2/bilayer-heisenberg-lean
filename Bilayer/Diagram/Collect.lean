module

public import Bilayer.Diagram.Wing

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Gathering equal matchings

The numeric keys below only determine an ordering. Equalities used
for cancellation are checked on the entire list of pairs. -/

def arrange {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0, l => l
  | _+1, [] => []
  | m+1, a::l =>
    let p := fun x => Nat.ble (key x) (key a)
    arrange key m (l.filter p) ++ a :: arrange key m (l.filter fun x => !p x)

theorem arrange_perm {α : Type} (key : α → ℕ) (m : ℕ) (l : List α) :
    (arrange key m l).Perm l := by
  induction m generalizing l with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l =>
      rw [arrange]
      exact List.perm_middle.trans (((ih _).append (ih _)).trans (List.filter_append_perm _ l) |>.cons _)

def tag (p : Cell) := (p.1+32).toNat * 64 + (p.2+32).toNat
def sortLeg (p : Leg) := if tag p.1 ≤ tag p.2 then p else p.swap
def code (p : Leg) := tag p.1 * 4096 + tag p.2
def serial (w : Net) := w.foldl (fun a p => a*16777216 + code p) 1
def tidy (w : Net) :=
  arrange code 12 (w.map sortLeg)

def stack (T : Batch) (e : Entry) : Batch :=
  match T with
  | [] => [e]
  | f::U => if e.2 = f.2 then (e.1+f.1,e.2)::U else e::f::U

def ranked (T : Batch) : Batch :=
  (arrange Prod.fst 72 (T.map fun e => ((serial e.2 * 2654435761) % 4294967291,e))).map Prod.snd

def gather (T : Batch) : Batch :=
  ((ranked T).foldl stack []).filter fun e => decide (e.1 ≠ 0)

def sorted (T : Batch) : Batch :=
  gather ((clean T).map fun e => (e.1,tidy e.2))

theorem tidy_local (n : ℕ) (z : ℝ) (w : Net) :
    localNet n z (tidy w) = localNet n z w := by
  unfold localNet weave tidy
  rw [((arrange_perm _ _ _).map _).prod_eq,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  simp only [comp_apply,sortLeg]
  split
  · rfl
  exact cord_swap ..

theorem stack_eq (n : ℕ) (z : ℝ) (T : Batch) (e : Entry) :
    read n z (stack T e) = (e.1:ℂ) • localNet n z e.2 + read n z T := by
  cases T with
  | nil => rfl
  | cons f U =>
    rw [stack]
    split
    next h => rw [read_cons,read_cons,Int.cast_add,add_smul,h,add_assoc]
    rfl

theorem read_fold (n : ℕ) (z : ℝ) (T U : Batch) :
    read n z (T.foldl stack U) = read n z T + read n z U := by
  induction T generalizing U with
  | nil => simp
  | cons e T ih =>
    rw [List.foldl_cons,ih,stack_eq,read_cons]; abel

theorem ranked_perm (T : Batch) : (ranked T).Perm T := by
  unfold ranked
  refine (List.Perm.map _ (arrange_perm _ _ _)).trans ?_
  simp [comp_def]

theorem read_gather (n : ℕ) (z : ℝ) (T : Batch) :
    read n z (gather T) = read n z T := by
  have hz (U : Batch) : read n z (U.filter fun e => decide (e.1 ≠ 0)) = read n z U := by
    induction U with
    | nil => rfl
    | cons e U ih =>
      rw [List.filter_cons,read_cons]
      split
      · rw [read_cons,ih]
      next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp
  rw [gather,hz,read_fold,read_nil,add_zero]
  exact ((ranked_perm T).map fun e => (e.1:ℂ) • localNet n z e.2).sum_eq

theorem read_sorted (n : ℕ) (z : ℝ) (T : Batch) :
    read n z (sorted T) = read n z T := by
  rw [sorted,read_gather,← read_clean n z T]
  simp only [read,List.map_map,comp_def,tidy_local]

end Bilayer.Triplet.Cluster.Diagram
