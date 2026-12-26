module

public import Bilayer.Overlap.Parse

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

/-! # Merge only terms with identical labelled endpoints

No injectivity of the sort key is required. Failure to put two matching
terms together merely misses a possible improvement to the upper bound.
-/

def Term.key : Term → ℕ
  | .one e => stamp e.2
  | .four f _ _ _ => ((f.a * 4096 + f.b)*4096 + f.c)*4096 + f.d + 1

def pushTerm : List Term → Term → List Term
  | .four f a b c :: T, .four g d e h =>
    if f = g then .four f (a+d) (b+e) (c+h) :: T
    else .four g d e h :: .four f a b c :: T
  | T, t => t :: T

def eval (n : ℕ) (z : ℝ) (T : List Term) := (T.map (Term.eval n z)).sum

theorem eval_cons (e : Term) (T : List Term) : eval n z (e::T) = Term.eval n z e + eval n z T :=
  List.sum_cons

theorem eval_push (T : List Term) (e : Term) :
    eval n z (pushTerm T e) = Term.eval n z e + eval n z T := by
  cases T with
  | nil => cases e <;> rfl
  | cons u T =>
    cases u <;> cases e <;> try rfl
    rw [pushTerm]
    split
    next h =>
      subst_vars
      simp only [eval_cons,Term.eval,joined,Int.cast_add,add_smul,smul_add]
      abel
    rfl

theorem eval_fold (T U : List Term) :
    eval n z (T.foldl pushTerm U) = eval n z T + eval n z U := by
  induction T generalizing U with
  | nil => simp [eval]
  | cons e T ih =>
    rw [List.foldl_cons,ih,eval_push,eval_cons]
    abel

/- The input already has a partially sorted key using 2654435761.
A distinct multiplier keeps the bounded partition from repeatedly
picking extreme pivots for those runs. -/
def sortedTerms (T : List Term) : List Term :=
  (arrange Prod.fst 72 (T.map fun e => ((e.key * 2246822519) % 4294967291,e))).map Prod.snd

theorem sorted_perm (T : List Term) : (sortedTerms T).Perm T := by
  unfold sortedTerms
  refine (List.Perm.map _ (arrange_perm _ _ _)).trans ?_
  simp [comp_def]

def mergeTerms (T : Rows) := (sortedTerms (T.map parse)).foldl pushTerm []

theorem parsed (T : Rows) : eval n z (T.map parse) = value n z T := by
  induction T with
  | nil => rfl
  | cons e T ih => rw [List.map_cons,eval_cons,ih,value_cons,parse_eval]

theorem merged (T : Rows) : eval n z (mergeTerms T) = value n z T := by
  rw [mergeTerms,eval_fold,show eval n z [] = 0 from rfl,add_zero,← parsed]
  exact ((sorted_perm _).map (Term.eval n z)).sum_eq

def priceTerms (s : Units) (j : ℕ) (T : List Term) := (T.map (Term.fee s j)).sum

theorem terms_bound (h : Domain s z t) (j : ℕ) (T : List Term) :
    t^j * total (eval n z T) ≤ cash (priceTerms s j T) := by
  have ht := h.nonneg
  induction T with
  | nil => simp [eval,priceTerms,cash]
  | cons e T ih =>
    rw [priceTerms,List.map_cons,List.sum_cons,← priceTerms,cash_add,eval_cons]
    exact (mul_le_mul_of_nonneg_left (total_add _ _) (by positivity : 0 ≤ t^j)).trans
      (by rw [mul_add]; exact add_le_add (Term.bound h j e) ih)

def grouped (s : Units) (j : ℕ) (T : Rows) := priceTerms s j (mergeTerms T)

theorem grouped_bound (h : Domain s z t) (j : ℕ) (T : Rows) :
    t^j * total (value n z T) ≤ cash (grouped s j T) := by
  rw [← merged]
  exact terms_bound h _ _

end Bilayer.Triplet.Cluster.Diagram.Overlap
