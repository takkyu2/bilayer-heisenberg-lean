module

public import Bilayer.Duplex.Apply
public import Bilayer.Reduction.Walk
public import XXZ.TraceScore

/-! Keep the rung degree as the index of a list throughout the commutator recursion. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Sheet
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Instrument Pulse.Axis Momentum Bands
open Bands.Spins (Terms Hit)
variable {w : World}


abbrev Plan := List (List Hit)

def route : Terms → Plan → Plan → Bool
  | [],[],[] => true
  | a::l,b::u,d::v => horizontal a.1 b && upward a.1 d && route l u v
  | _,_,_ => false

def line (w : World) (p c) (l : Terms) := Dots.lin l (tensor w p c)

theorem linear (w : World) (x : ℂ) (A B : Op (Vertex w.L)) :
    slope w (x • A+B) = x • slope w A+slope w B := by
  rw [slope,slope,slope,ad_linear,ad_smul,smul_add,smul_comm x]

theorem advance_line {l u v} (h : route l u v) (p c) :
    ∀ᶠ w in large, slope w (line w p c l) =
      line w p c (Bands.Spins.work l u) + (w.g:ℂ) • line w p c (Bands.Spins.work l v) := by
  induction l generalizing u v with
  | nil =>
    cases u <;> cases v <;> first | contradiction | simp [line,Dots.lin,slope,adOp,Bands.Spins.work]
  | cons a l ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      cases v with
      | nil => contradiction
      | cons d v =>
        simp only [route,Bool.and_eq_true] at h
        filter_upwards [ih h.2,column_step h.1.1 h.1.2 p c] with w hw h'
        have h₁ (x y : Terms) : line w p c (x++y) = line w p c x + line w p c y :=
          Dots.total_append ..
        rw [Bands.Spins.work,Bands.Spins.work,h₁,h₁]
        change slope w ((a.2:ℂ) • tensor w p c a.1 + line w p c l) = _
        rw [linear,h',hw]
        simp only [out,line,Layers.Sheet.scaled_lin (w:=w),smul_add,smul_comm (a.2:ℂ) (w.g:ℂ)]
        abel

abbrev Column := List Terms

def series (w : World) (p : Cell) (c : Dots.Dye) : Column → Op (Vertex w.L)
  | [] => 0
  | l::u => line w p c l + (w.g:ℂ) • series w p c u

def schedule : Column → List (Plan × Plan) → Bool
  | [],[] => true
  | l::u,(v,t)::h => route l v t && schedule u h
  | _,_ => false

def fronts : Terms → Column → List (Plan × Plan) → Column
  | b, l::u,(v,t)::h => Bands.Spins.clean (b ++ Bands.Spins.work l v) ::
      fronts (Bands.Spins.work l t) u h
  | b,_,_ => [Bands.Spins.clean b]

theorem next_series {u h} (hs : schedule u h) (p c) (b) :
    ∀ᶠ w in large, series w p c (fronts b u h) = line w p c b + slope w (series w p c u) := by
  induction u generalizing h b with
  | nil =>
    cases h
    · exact Eventually.of_forall fun w => by
        simp [fronts,series,line,Layers.Sheet.clean_eq (w:=w),slope,adOp]
    contradiction
  | cons l u ih =>
    cases h with
    | nil => contradiction
    | cons t h =>
      obtain ⟨v,r⟩ := t
      rw [schedule,Bool.and_eq_true] at hs
      filter_upwards [ih hs.2 (Bands.Spins.work l r),advance_line hs.1 p c] with w hw he
      rw [fronts,series,hw,series,add_comm (line w p c l),linear,he]
      have hb (a : Terms) : line w p c (Bands.Spins.clean (b ++ a)) =
          line w p c b + line w p c a := by
        rw [line,Layers.Sheet.clean_eq (w:=w)]
        exact Dots.total_append ..
      rw [hb,smul_add]
      abel

def wave (w : World) (p : Cell) (c : Dots.Dye) : ℕ → Op (Vertex w.L)
  | 0 => Complex.I • ink w (join p false) c
  | k+1 => slope w (wave w p c k)

def ColumnFor (n : ℕ) (u : Column) :=
  ∀ p c, ∀ᶠ w in large, wave w p c n = series w p c u

theorem initial_ok : ColumnFor 0 [Bands.Spins.initial] := by
  have he : Dots.tile 67593 = (1,[join 0 false]) := by decide +kernel
  intro p c
  apply Eventually.of_forall
  intro w
  have ht : Dots.twist 1 = Complex.I := by simp [Dots.twist]
  simp [wave,series,line,Bands.Spins.initial,Dots.lin,tensor,he,Dots.push,part,art,
    Dots.row,Dots.fill,Dots.tops,draw,Dots.sgn,run,ht]

def advances (u : Column) (steps : List (Plan × Plan)) (r : Column) :=
  schedule u steps && (fronts [] u steps == r)

theorem ColumnFor.next {n u h v} (hu : ColumnFor n u) (hv : advances u h v) : ColumnFor (n+1) v := by
  rw [advances,Bool.and_eq_true,beq_iff_eq] at hv
  intro p c
  filter_upwards [hu p c,next_series hv.1 p c []] with w hw hs
  rw [wave,hw,← hv.2,hs]
  simp [line,Dots.lin]

end XY.Square.Layers.Both.Sheet
