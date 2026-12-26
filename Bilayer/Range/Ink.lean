module

public import Bilayer.Range.Render

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep


/-! # Integer arithmetic for the two sign sums -/

structure Ink where
  r : ℤ
  i : ℤ

namespace Ink

def real (z : ℤ) : Ink := ⟨z,0⟩
def add (s t : Ink) : Ink := ⟨s.r+t.r,s.i+t.i⟩
def mul (s t : Ink) : Ink := ⟨s.r*t.r-s.i*t.i,s.r*t.i+s.i*t.r⟩
def cast (s : Ink) : ℂ := s.r + s.i * Complex.I

theorem cast_real (z : ℤ) : (real z).cast = (z:ℂ) := by simp [cast,real]
theorem cast_add (s t : Ink) : (s.add t).cast = s.cast + t.cast := by
  simp only [add,cast,Int.cast_add]
  ring
theorem cast_mul (s t : Ink) : (s.mul t).cast = s.cast * t.cast := by
  simp only [mul,cast,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination (-(s.i:ℂ)*t.i) * Complex.I_sq

theorem cast_re (s : Ink) : s.cast.re = (s.r:ℝ) := by simp [cast]

variable {ι : Type}

def all (f : ι → Ink) : List ι → Ink
  | [] => real 1
  | i::l => (f i).mul (all f l)

def many (f : ι → Ink) : List ι → Ink
  | [] => real 0
  | i::l => (f i).add (many f l)

theorem all_spec {f : ι → Ink} {g : ι → ℂ} {u : ι → ℤ} (s : List ι)
    (h : ∀ i, (f i).cast = u i * g i) :
    (all f s).cast = ((s.map u).prod:ℤ) * (s.map g).prod := by
  induction s with
  | nil => simp [all,cast_real]
  | cons i l ih =>
    rw [all,cast_mul,h i,ih]
    simp only [List.map_cons,List.prod_cons,Int.cast_mul]
    ring

theorem many_spec {f : ι → Ink} {g : ι → ℂ} {u : ℤ} (s : List ι)
    (h : ∀ i, (f i).cast = u * g i) :
    (many f s).cast = u * (s.map g).sum := by
  induction s with
  | nil => simp [many,cast_real]
  | cons i l ih => simp [many,cast_add,h,ih,mul_add]

theorem prod_pos {u : ι → ℤ} (s : List ι) (h : ∀ i, 0 < u i) : 0 < (s.map u).prod := by
  induction s with
  | nil => simp
  | cons i l ih => exact mul_pos (h i) ih

end Ink

def eye (b : Bool) : Ink := if b then ⟨1,0⟩ else ⟨0,1⟩

def inInt (b : Bool) (l : List Pin) (y m : ℕ) (i : Pin) : Ink :=
  if i ∈ l then
    if y.testBit i.val then
      if m.testBit i.val then if b then ⟨-1,0⟩ else ⟨0,-1⟩ else eye b
    else Ink.real 1
  else Ink.real 2

theorem inInt_spec (b : Bool) (l : List Pin) (y m : ℕ) (i : Pin) :
    (inInt b l y m i).cast = (↑(2:ℤ):ℂ) * inside b l y m i := by
  by_cases hi : i ∈ l
  · cases b <;> cases h : y.testBit i.val <;> cases ht : m.testBit i.val <;>
      norm_num [inInt,hi,h,ht,eye,Ink.cast,Ink.real,inside,signPart,phase,pm] <;> ring
  simp [inInt,hi,Ink.cast_real,inside]

end Bilayer.Range
