module

public import Bilayer.Paths.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # Separating one-pair words without losing any coefficient -/

def short (e : Row) := Nat.ble e.2.length 1

def stocks (j : ℕ) (T : Rows) : Plan :=
  match T with
  | [] => []
  | x :: t => [item j (x :: t)]

def splitOne (a : Item) :=
  stocks a.deg (a.rows.filter short) ++ stocks a.deg (a.rows.filter fun e => !short e)

def separate (V : Plan) := V.flatMap splitOne

theorem divide (T : Rows) (n : ℕ) (z : ℝ) :
    value n z (T.filter short) + value n z (T.filter fun e => !short e) = value n z T := by
  induction T with
  | nil => simp [value,Diagram.read,table]
  | cons e T ih =>
    cases he : short e <;> simp only [List.filter_cons,he,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,value_cons]
    · rw [add_left_comm,ih]
    rw [add_assoc,ih]

theorem eval_stocks (j : ℕ) (T : Rows) (n : ℕ) (z t : ℝ) :
    interpret n z t (stocks j T) = (t:ℂ)^j • value n z T := by
  cases T with
  | nil => simp [stocks,value,table,Diagram.read]
  | cons e T => rw [stocks,calc_cons',calc_empty,add_zero]; rfl

theorem eval_separate (V : Plan) (n : ℕ) (z t : ℝ) :
    interpret n z t (separate V) = interpret n z t V := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [separate,List.flatMap_cons,calc_join,← separate,ih,splitOne,calc_join,eval_stocks,
      eval_stocks,← smul_add,divide,calc_cons']
    rfl

theorem mem_stocks {T : Rows} {j : ℕ} (h : b ∈ stocks j T) : b = item j T := by
  cases T <;> simp_all [stocks]

theorem paid_separate (hr : Domain s z t) (n : ℕ) (V : Plan) :
    Paid s n z t (separate V) := by
  intro b hb
  obtain ⟨a,_,hx⟩ := List.mem_flatMap.mp hb
  rcases List.mem_append.mp hx with h|h <;> rw [mem_stocks h] <;> exact item_paid hr _ _ _

theorem in_separate {e : Entry} (hb : b ∈ separate V) (he : e ∈ table b.rows) :
    ∃ a ∈ V, e ∈ table a.rows := by
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hb
  refine ⟨a,ha,?_⟩
  rcases List.mem_append.mp hx with h|h <;> rw [mem_stocks h] at he <;>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he <;>
    exact List.mem_map_of_mem (List.mem_filter.mp hp).1

end Bilayer.Triplet.Cluster.Diagram.Slices
