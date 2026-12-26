module

public import Bilayer.Reduction.Expand
public import XXZ.DotsPairs

/-! Adapt the operator identities in XXZ.DotsPairs to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Pairs Match Pattern flat flat_map flat_add flat_length carry fill_len fill_card sgn fill tops pairsPoly lines row twist)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

def chain (w : World) (U : Dots.Match) :=
  (U.map fun a => link w a.1 a.2).prod

def moment (w : World) (U : Dots.Match) := (ev w.ψ (chain w U)).re

theorem chain_append (w : World) (U V : Dots.Match) :
    chain w (U++V) = chain w U * chain w V := by simp [chain]

theorem draw_pair (w : World) (u : List Cell) (x y : Cell) (s : Dots.Pattern)
    (h : ∀ a ∈ s, a.2.length = u.length) :
    draw w (u++[x,y]) (s.flatMap fun a => [(a.1,a.2 ++ [.x,.x]),(a.1,a.2 ++ [.y,.y]),
      (a.1,a.2 ++ [.z,.z])]) = draw w u s * link w x y := by
  induction s with
  | nil => simp [draw]
  | cons a s ih =>
    have hl := (h a List.mem_cons_self).symm
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,draw,
      List.zip_append hl,run_append,ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    simp only [List.zip_cons_cons,List.zip_nil_left,run,mul_one,link,pair,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,ink]
    abel

theorem draw_matching (w : World) (u : Dots.Match) :
    draw w (Dots.flat u) (Dots.fill u.length (Dots.tops 0 .z)) = chain w u := by
  induction u using List.reverseRecOn with
  | nil => simp [Dots.flat,chain,Dots.fill,Dots.tops,draw,Dots.sgn,run]
  | append_singleton u a ih =>
    rw [Dots.flat_add,List.length_append,List.length_singleton,Dots.fill,chain_append]
    change draw w (Dots.flat u ++ [a.1,a.2]) _ = _
    rw [draw_pair _ _ _ _ _ (fun b hb => (Dots.fill_len _ _ hb).trans (Dots.flat_length _).symm),ih]
    simp [chain]

theorem pairs_eval (w p u) :
    evaluate w p (Dots.pairsPoly u) = chain w (Dots.carry p u) := by
  rw [Dots.pairsPoly,Dots.lines,line_art,art,← Dots.flat_map,← draw_matching]
  simp only [Dots.row,Dots.flat_length,Dots.carry,List.length_map,Nat.sub_zero,Dots.twist,
    Nat.mul_div_cancel _ (show 0 < 2 by decide),Nat.mul_mod_left,ite_true,one_smul]

theorem moment_bound (w : World) (u : Dots.Match) : |moment w u| ≤ 3^u.length := by
  have he (s : Dots.Pattern) : ‖ev w.ψ (draw w (Dots.flat u) s)‖ ≤ s.length := by
    induction s with
    | nil => simp [draw]
    | cons a l ih =>
      rw [draw,ev_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      refine (norm_add_le _ _).trans ?_
      rw [ev_smul,norm_mul,show ‖Dots.sgn a.1‖ = 1 by cases a.1 <;> simp [Dots.sgn],one_mul]
      rw [add_comm (l.length:ℝ)]
      exact add_le_add (run_norm _ _) ih
  rw [moment,← draw_matching]
  exact (Complex.abs_re_le_norm _).trans ((he _).trans (by rw [Dots.fill_card]; norm_cast))

end XY.Square.Layers
