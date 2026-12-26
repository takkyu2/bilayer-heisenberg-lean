module

public import Bilayer.Duplex.Pages
public import XXZ.AtlasPatch

/-! Patch for operators on both layers, adapted from Bilayer.Reduction.Patch. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}
  {F : Dots.Atlas.Family} {p q : Dots.Atlas.Region} {x y : World → ℝ}

variable {r : Dots.Atlas.Region} {a b c : Dots.Atlas.Pages}

theorem transpose (hf : Dots.Atlas.Certified F) (hp : Good F p) (hq : Good F q) (w) :
    blockForm F w q p = blockForm F w p q := by
  rw [blockForm,Dots.total_comm,blockForm]
  exact Dots.total_eq fun i hi => Dots.total_eq fun j hj => bond_symm hf hq hp hj hi w

theorem left_join (F w p q r) : blockForm F w (p++q) r =
    blockForm F w p r + blockForm F w q r := Dots.total_append ..

theorem right_join (F w p q r) : blockForm F w p (q++r) =
    blockForm F w p q + blockForm F w p r := by simp only [blockForm,Dots.total_append,Dots.total_add]

def Cross (D : Dots.Index) (n : ℕ) (F : Dots.Atlas.Family) (p q : Dots.Atlas.Region) (a : Dots.Atlas.Pages) :=
  Gives D n a (fun w => blockForm F w p q)

theorem Cross.stack (ha : Cross D n F p r a) (hb : Cross D n F q r b) :
    Cross D n F (p++q) r (Dots.Atlas.join a b) := by
  simp only [Cross,left_join]
  exact Gives.add ha hb

theorem Cross.attach (ha : Cross D n F p q a) (hb : Cross D n F p r b) :
    Cross D n F p (q++r) (Dots.Atlas.join a b) := by
  simp only [Cross,right_join]
  exact Gives.add ha hb

theorem square_join (hf : Dots.Atlas.Certified F) (hp : Good F p) (hq : Good F q)
    (ha : Cross D n F p p a) (hb : Cross D n F p q b) (hc : Cross D n F q q c) :
    Cross D n F (p++q) (p++q) (Dots.Atlas.forms a b c) := by
  filter_upwards [((Gives.add ha (Gives.mul hb 2)).add hc)] with w hw
  have he : blockForm F w (p++q) (p++q) =
      blockForm F w p p + ((2:ℤ):ℝ)*blockForm F w p q + blockForm F w q q := by
    rw [left_join,right_join,right_join,transpose hf hp hq]
    push_cast
    ring
  rw [he]
  exact hw

def Profits (D : Dots.Index) (n : ℕ) (a : Dots.Atlas.Pages) :=
  ∀ᶠ w in large, ∃ z : ℝ, Amount D n a w z ∧ 0 ≤ z

theorem square_all (hf : Dots.Atlas.Certified F) (hp : Good F p) (ha : Cross D n F p p a) :
    Profits D n a := by
  filter_upwards [ha,blocks_pos hf hp] with w hw h' using ⟨_,hw,h'⟩

theorem square_done (hf : Dots.Atlas.Certified F) (hp : Good F p) (ha : Cross D n F p p a) :
    Profits D n a := square_all hf hp ha

theorem Profits.add (ha : Profits D n a) (hb : Profits D n b) : Profits D n (Dots.Atlas.join a b) := by
  filter_upwards [ha,hb] with w hw h'
  obtain ⟨u,hu,hu'⟩ := hw
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨_,hu.add hv,add_nonneg hu' hv'⟩


open Dots (Index)
open Dots.Atlas (Family Region Script Slice agrees)

def testCross (D : Index) (n : ℕ) (B : Book) (F : Family) (p q : Region)
    (d : ℕ) (s : Script) (l : Slice) :=
  agrees D n l none (panel B (D ∘ l.labels) s F d q p 0)

def testCorner (D : Index) (n : ℕ) (B : Book) (F : Family) (p : Region)
    (d : ℕ) (s : Script) (l : Slice) :=
  agrees D n l none (triangle B (D ∘ l.labels) s F d p 0)

theorem panel_done {B s l} (hq : Good F q) (h : testCross D n B F p q d s l) :
    Cross D n F p q (Dots.Atlas.spread l) :=
  relocate (E:=none) (panel_ok B (D ∘ l.labels) s d p 0 hq) h

theorem corner_done {B s l} (hf : Dots.Atlas.Certified F) (hp : Good F p)
    (h : testCorner D n B F p d s l) : Cross D n F p p (Dots.Atlas.spread l) :=
  relocate (E:=none) (triangle_ok B (D ∘ l.labels) s d 0 hf hp) h

end XY.Square.Layers.Both.Atlas
