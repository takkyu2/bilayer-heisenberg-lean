module

public import Bilayer.Gates.Deep.Grid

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

variable {P : List Fee} {l r : List Report}

theorem collected_bound (m q : ℕ) (P : List Fee) (l r : List Report) {b : ℕ}
    (h : due m q P * unit + gross (collect (flat l)) (collect (flat r)) +
      (flat l).length*(flat r).length*unit ≤
      (b+saving m (remaining m q P) (productList productFee l r))*unit) :
    due m q (P ++ productList productFee l r) ≤ b := by
  rw [gross_collect] at h
  rw [due_add]
  have hs := congrArg (fun x => x*unit) (due_save m (remaining m q P) (productList productFee l r))
  have ha := grid_sum l r
  simp only [add_mul,unit] at hs ha h
  omega

def front (s : Units) (m : ℕ) (X Y : List Report) (V W Z H D : List Fee) :=
  let c := prices s [seedItem]
  c ++ V ++ W ++ Z ++ productList scatterBill X Y ++ loops X ++ loops Y ++
    multiplyPrices c D ++ fullTrace s m X Y H D

def upper (L : List ℕ) (X Y A : List Report) := A ++ rowsOf L productFee X Y

def lower (s : Units) (L : List ℕ) (m : ℕ) (X Y B : List Report) :=
  B ++ restOf m (rowsOf L (contractBill s) X Y)

def checkGrid (m q : ℕ) (P : List Fee) (l r : List Report) (b : ℕ) :=
  due m q P * unit + gross (collect (flat l)) (collect (flat r)) +
    (flat l).length*(flat r).length*unit ≤
    (b + saving m (remaining m q P) (productList productFee l r))*unit

theorem check_ok {s : Units} {m k q b : ℕ} {L : List ℕ}
    {X Y A B : List Report} {V W Z H D : List Fee}
    (h : checkGrid m q (front s k X Y V W Z H D) (upper L X Y A) (lower s L k X Y B) b) :
    due m q (statement s L k X Y A B V W Z H D) ≤ b :=
  collected_bound m q (front s k X Y V W Z H D) (upper L X Y A) (lower s L k X Y B) h

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
