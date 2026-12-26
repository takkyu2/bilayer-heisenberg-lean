module

public import Bilayer.Gates.Deep.Pool

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Diagram.Compact Weighted Slices Overlap Stamp

/-! Separate substitution from normalization of the large closed fee lists. -/

variable {s : Units} {L : List ℕ} {X Y Z : Plan} {k m q b : ℕ} {F : ℕ → Rows}
variable {A B C D : List Report} {U V W H T : List Fee}

theorem assemble_cost
    (hA : listPrice s L X = A) (hB : listPrice s L Y = B)
    (hC : listPrice s L Z = C)
    (hD : listPrice s L (reprice (separate (early k F)) ++ later k (cutZ Z)) = D)
    (hU : prices s X = U) (hV : prices s Y = V) (hW : prices s Z = W)
    (hH : prices s (reprice (separate (early k F))) = H) (hT : prices s (cutZ Z) = T)
    (h : due m q (statement s k A B (A ++ B ++ C) D U V W H T) ≤ b) :
    sumPlan s (reject m q (scheme L k F X Y Z)) ≤ b := by
  rw [sum_reject,prices_scheme,hA,hB,hC,hD,hU,hV,hW,hH,hT]
  exact h

namespace Deep

theorem assemble_cost
    (hA : listPrice s L X = A) (hB : listPrice s L Y = B)
    (hC : listPrice s L Z = C)
    (hD : listPrice s L (reprice (separate (early k F)) ++ later k (cutZ Z)) = D)
    (hU : prices s X = U) (hV : prices s Y = V) (hW : prices s Z = W)
    (hH : prices s (reprice (separate (early k F))) = H) (hT : prices s (cutZ Z) = T)
    (h : due m q (statement s L k A B (A ++ B ++ C) D U V W H T) ≤ b) :
    sumPlan s (reject m q (scheme L k F X Y Z)) ≤ b := by
  rw [sum_reject,prices_scheme,hA,hB,hC,hD,hU,hV,hW,hH,hT]
  exact h

theorem assemble_grid {l r : List Report} {P : List Fee} {a d i j : ℕ} {u v : List Ticket}
    (hu : collect (flat l) = u) (hv : collect (flat r) = v)
    (ha : due m q P = a) (hd : remaining m q P = d)
    (hi : (flat l).length*(flat r).length = i)
    (hj : saving m d (productList productFee l r) = j)
    (h : a * unit + gross u v + i * unit ≤ (b+j) * unit) :
    checkGrid m q P l r b := by
  unfold checkGrid
  rw [ha,hu,hv,hi,hd,hj]
  exact h

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
