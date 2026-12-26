module

public import Bilayer.Reduction.Hits
public import XXZ.TraceWalk

/-! TraceWalk on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

theorem clean_eq (l : Bands.Spins.Terms) (f : ℕ → Op (Vertex w.L)) : Dots.lin (Bands.Spins.clean l) f = Dots.lin l f := by
  have hf (r : Bands.Spins.Terms) : Dots.lin (r.filter fun a => a.2 != 0) f = Dots.lin r f := by
    induction r with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a.2 = 0
      · simp only [List.filter_cons,h,bne_self_eq_false,Bool.false_eq_true,ite_false,ih]
        simp [Dots.lin,h]
      · simp only [List.filter_cons,bne_iff_ne,ite_eq_left h,Dots.lin,Dots.total_cons] at ih ⊢
        rw [ih]
  have hs (a : ℕ × ℤ) (r : Bands.Spins.Terms) :
      Dots.lin (Bands.Spins.splice a r) f = (a.2:ℂ) • f a.1 + Dots.lin r f := by
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [Bands.Spins.splice,cond_eq_ite,Nat.beq_eq]
      split
      · rename_i h; simp only [Dots.lin,Dots.total_cons,h,Int.cast_add,add_smul,add_assoc]
      · rfl
  have hm (r : Bands.Spins.Terms) : Dots.lin (r.foldr Bands.Spins.splice []) f = Dots.lin r f := by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.foldr_cons,hs,ih]; rfl
  rw [Bands.Spins.clean,hf,hm]
  exact ((Bands.Spins.arrange_perm 11 l).map _).sum_eq

theorem scaled_lin (x : ℤ) (l : Bands.Spins.Terms) (f : ℕ → Op (Vertex w.L)) :
    Dots.lin (l.map fun b => (b.1,x*b.2)) f = (x:ℂ) • Dots.lin l f := by
  induction l with
  | nil => simp [Dots.lin]
  | cons a l ih =>
    simp only [Dots.lin,Dots.total_cons,List.map_cons,Int.cast_mul,smul_add,smul_smul] at ih ⊢
    rw [ih]

theorem propagation {l : Bands.Spins.Terms} {v : List (List Bands.Spins.Hit)} (h : Bands.Spins.walkOK l v) (p : Cell) (c : Dots.Dye) :
    ∀ᶠ w in large, deriv w (Dots.lin l (tensor w p c)) = Dots.lin (Bands.Spins.work l v) (tensor w p c) := by
  induction l generalizing v with
  | nil =>
    cases v
    · simp [Bands.Spins.work,Dots.lin,deriv,adOp]
    contradiction
  | cons a l ih =>
    cases v with
    | nil => contradiction
    | cons u v =>
      rw [Bands.Spins.walkOK,Bool.and_eq_true] at h
      filter_upwards [ih h.2,hits h.1 p c] with w hw h'
      have hd (A B : Op (Vertex w.L)) :
          deriv w ((a.2:ℂ) • A + B) = (a.2:ℂ) • deriv w A + deriv w B := by
        rw [deriv,deriv,deriv,ad_linear,ad_smul,smul_add,smul_comm (a.2:ℂ)]
      have app (x y : Bands.Spins.Terms) : Dots.lin (x++y) (tensor w p c) =
          Dots.lin x (tensor w p c) + Dots.lin y (tensor w p c) := Dots.total_append ..
      rw [Bands.Spins.work,app,scaled_lin (w:=w)]
      change deriv _ ((a.2:ℂ) • tensor w p c a.1 + Dots.lin l _) = _
      rw [hd,hw,h']

end Sheet
end XY.Square.Layers
