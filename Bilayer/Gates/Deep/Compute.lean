module

public import Bilayer.Gates.Deep.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

namespace Deep

def rowsOf (L : List ℕ) (fee : ℕ → ℕ → ℕ) (l r : List Report) : List Report :=
  l.flatMap fun a => r.map fun b => (a.1+b.1,subtotal L fee a.2 b.2)

def restOf (m : ℕ) (l : List Report) := l.filter fun a => Nat.ble (m+1) a.1

theorem report_delayed (s : Units) (m : ℕ) (A : Ledger) :
    report s (delayed m A) = restOf m (report s A) := by
  simp [report,delayed,restOf,List.filter_map,comp_def]

theorem report_joinLedger (s : Units) (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ)
    (f : Item → Item → Item) (hd : ∀ a b, (f a b).deg = a.deg+b.deg) (V W : Plan) :
    report s (joinLedger L fee f V W) =
      rowsOf L (fee s) (listPrice s L V) (listPrice s L W) := by
  simp only [report,joinLedger,rowsOf,listPrice,List.map_flatMap,List.flatMap_map,
    List.map_map,comp_def,record,rebill,revise,hd]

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
      restOf m (rowsOf L (contractBill s) (listPrice s L X) (listPrice s L Y)) := by
  rw [traceList,report_append,report_marked,report_delayed,
    report_joinLedger _ _ _ _ (by intros; rfl)]

theorem report_adjustList (s : Units) (L : List ℕ) (X Y Z : Plan) :
    report s (adjustList L X Y Z) =
      (listPrice s L X ++ listPrice s L Y ++ listPrice s L Z) ++
      rowsOf L productFee (listPrice s L X) (listPrice s L Y) := by
  rw [adjustList,report_append,report_minus,report_marked,report_joinLedger _ _ _ _ (by intros; rfl)]
  simp only [listPrice,List.map_append]

def statement (s : Units) (L : List ℕ) (m : ℕ) (X Y A B : List Report) (V W Z H D : List Fee) : List Fee :=
  let c := prices s [seedItem]
  let w := rowsOf L (contractBill s) X Y
  let x := A ++ rowsOf L productFee X Y
  let y := B ++ restOf m w
  c ++ V ++ W ++ Z ++ productList scatterBill X Y ++ loops X ++ loops Y ++
    multiplyPrices c D ++ fullTrace s m X Y H D ++ productList productFee x y

theorem prices_scheme (s : Units) (L : List ℕ) (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :
    prices s (scheme L m F X Y Z) =
      statement s L m (listPrice s L X) (listPrice s L Y)
        ((listPrice s L X ++ listPrice s L Y ++ listPrice s L Z))
        (listPrice s L (reprice (separate (early m F)) ++ later m (cutZ Z)))
        (prices s X) (prices s Y) (prices s Z)
        (prices s (reprice (separate (early m F)))) (prices s (cutZ Z)) := by
  simp only [scheme,prices_append,prices_flip,prices_rotate,prices_mul,prices_turns,
    prices_traceList,prices_tensor,report_adjustList,report_traceList,spread]
  rw [prices_rebill _ _ _ _ (by intros; rfl)]
  rfl

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
