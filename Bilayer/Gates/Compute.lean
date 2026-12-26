module

public import Bilayer.Gates.Costs

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

theorem prices_rebill (s : Units) (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ)
    (f : Item → Item → Item) (hd : ∀ a b, (f a b).deg = a.deg+b.deg) (V W : Plan) :
    prices s (couple (rebill L fee f) V W) =
      productList (fee s) (listPrice s L V) (listPrice s L W) := by
  simp only [prices,couple,productList,listPrice,List.map_flatMap,List.flatMap_map,
    List.map_map,comp_def,rebill,revise,hd,combo]

def loops : List Report → List Fee
  | [] => []
  | a::l => (a.1+a.1,(price hopBill a.2 a.2+1)/2) :: (l.map (combo hopBill a) ++ loops l)

theorem prices_turns (s : Units) (L : List ℕ) (V : Plan) :
    prices s (turns L V) = loops (listPrice s L V) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    simp only [turns,prices,listPrice,loops,List.map_cons,List.map_append,List.map_map,comp_def] at ih ⊢
    rw [ih]
    rfl

def fullTrace (s : Units) (m : ℕ) (X Y : List Report) (H D : List Fee) :=
  H ++ (after m D ++ after m (productList (contractBill s) X Y))

theorem prices_traceList (s : Units) (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    prices s (terms (traceList L m F X Y Z)) =
      fullTrace s m (listPrice s L X) (listPrice s L Y)
        (prices s (reprice (separate (early m F)))) (prices s (cutZ Z)) := by
  rw [trace_terms,tracePlan,prices_append,prices_later,prices_append,leftRight,
    prices_rebill _ _ _ _ (by intros; rfl)]
  simp only [fullTrace,after,List.filter_append]

theorem report_traceList (s : Units) (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    report s (traceList L m F X Y Z) =
      listPrice s L (reprice (separate (early m F)) ++ later m (cutZ Z)) ++
      nonsplit (after m (productList (contractBill s) (listPrice s L X) (listPrice s L Y))) := by
  rw [traceList,report_append,report_marked,report_blind,prices_later,leftRight,
    prices_rebill _ _ _ _ (by intros; rfl)]

theorem report_minus (s : Units) (A : Ledger) : report s (reversed A) = report s A := by
  simp [report,reversed,negate,comp_def]

theorem report_adjustList (s : Units) (L : List ℕ) (X Y Z : Plan) :
    report s (adjustList L X Y Z) =
      (listPrice s L X ++ listPrice s L Y ++ listPrice s L Z) ++
      nonsplit (productList productFee (listPrice s L X) (listPrice s L Y)) := by
  rw [adjustList,report_append,report_minus,report_marked,report_blind,pricedMul,
    prices_rebill _ _ _ _ (by intros; rfl)]
  simp only [listPrice,List.map_append]

def statement (s : Units) (m : ℕ) (X Y A B : List Report) (V W Z H D : List Fee) : List Fee :=
  let c := prices s [seedItem]
  let w := productList (contractBill s) X Y
  let x := A ++ nonsplit (productList productFee X Y)
  let y := B ++ nonsplit (after m w)
  c ++ V ++ W ++ Z ++ productList scatterBill X Y ++ loops X ++ loops Y ++
    multiplyPrices c D ++ fullTrace s m X Y H D ++ productList productFee x y

theorem prices_scheme (s : Units) (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    prices s (scheme L m F X Y Z) =
      statement s m (listPrice s L X) (listPrice s L Y)
        ((listPrice s L X ++ listPrice s L Y ++ listPrice s L Z))
        (listPrice s L (reprice (separate (early m F)) ++ later m (cutZ Z)))
        (prices s X) (prices s Y) (prices s Z)
        (prices s (reprice (separate (early m F)))) (prices s (cutZ Z)) := by
  simp only [scheme,prices_append,prices_flip,prices_rotate,prices_mul,prices_turns,
    prices_traceList,prices_tensor,report_adjustList,report_traceList,spread]
  rw [prices_rebill _ _ _ _ (by intros; rfl)]
  rfl

end Bilayer.Triplet.Cluster.Diagram.Gates
