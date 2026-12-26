module

public import Bilayer.Duplex.Fast
public import Bilayer.Duplex.Motions
public import Bilayer.Duplex.Report
public import XXZ.AtlasLookup

/-! Lookup for operators on both layers, adapted from Bilayer.Reduction.Lookup. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}


open Dots (Index testR monomial Lin Pairs sumR matchKey Report blank tileKey imageOk)
open Dots.Atlas (Checked transfer Rules pairTest lhs Proof Script assign)

structure Book where
  locations : Checked motion
  patterns : Checked Dots.Atlas.transfer
  rules : Rules
  extra : ℕ → List ℕ

def token (B : Book) (D : Index) (k i j l : ℕ) (c : ℤ) :=
  let x := B.locations.data i
  let e := B.patterns.data j
  testR (Nat.ble (Nat.succ i) B.locations.size && Nat.ble (Nat.succ j) B.patterns.size &&
    Dots.Atlas.pairTest x e && Nat.beq (Dots.Atlas.lhs x e) k && Nat.beq (rightKey x e) (D l)) (monomial l c)

def consult (B : Book) (D : Index) (k z : ℕ) (c : ℤ) :=
  token B D k (Nat.land z 262143) (Nat.land (Nat.shiftRight z 18) 32767)
    (Nat.shiftRight z 33) c

def reduce (B : Book) (D : Index) (p : ℕ) (H : Index) : Lin (Pairs ℕ) → ℕ → Report
  | [], _ => blank
  | a::u, i => sumR (consult B D (matchKey p a.1) (H i) a.2)
      (reduce B D p H u (Nat.succ i))

def interpret (B : Book) (D : Index) (H : Index) (r : Proof) (p X Y i : ℕ) :=
  testR (Nat.beq (tileKey p r.T.left) X && Nat.beq (tileKey p r.T.right) Y &&
    imageOk p r.n 0) (reduce B D p H r.T.rhs i)

def query (B : Book) (D : Index) (s : Script) (X Y i : ℕ) :=
  let v := s.calls i
  let j := Nat.land v 4095
  interpret B D s.words (B.rules j) (assign X Y (B.extra j)) X Y (Nat.shiftRight v 12)

theorem token_ok (B D k i j l c) :
    Comes D (token B D k i j l c) (fun w => (c:ℝ)*moment w (Dots.unpack k)) := by
  apply Comes.test
  intro h
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  filter_upwards [oriented (B.locations.get h.1.1.1.1) (B.patterns.get h.1.1.1.2)
    h.1.1.2] with w hw
  rw [← h.1.2,hw,h.2]
  exact Dots.means_mono l c

theorem reduce_ok (B D p H) (l : Dots.Lin (Dots.Pairs ℕ)) (i) (h : l.all fun x => Dots.small n x.1) :
    Comes D (reduce B D p H l i)
      (fun w => Dots.val (fun u => moment w (Dots.carry (Dots.picture p n) u)) l) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have he := token_ok B D (Dots.matchKey p a.1) (Nat.land (H i) 262143)
      (Nat.land (Nat.shiftRight (H i) 18) 32767) (Nat.shiftRight (H i) 33) a.2
    rw [Dots.match_eq _ h.1] at he
    exact he.add (ih _ h.2)

theorem interpret_ok (B D H r p X Y i) :
    Comes D (interpret B D H r p X Y i) (fun w => full w (Dots.tile X) (Dots.tile Y)) := by
  apply Comes.test
  intro hh
  have hs := r.bound
  simp only [Dots.Template.sized,Bool.and_eq_true] at hs
  simp only [Bool.and_eq_true,Nat.beq_eq] at hh
  filter_upwards [fast_ok r.valid (Dots.picture_inj hh.2),
    reduce_ok B D p H _ i hs.2] with w hw h'
  rw [← hh.1.1,← hh.1.2,Dots.tile_eq _ hs.1.1,Dots.tile_eq _ hs.1.2,hw]
  exact h'

theorem query_ok (B D s X Y i) :
    Comes D (query B D s X Y i) (fun w => full w (Dots.tile X) (Dots.tile Y)) := interpret_ok ..

end XY.Square.Layers.Both.Atlas
