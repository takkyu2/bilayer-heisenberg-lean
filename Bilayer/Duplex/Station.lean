module

public import Bilayer.Duplex.Pairs
public import XXZ.DotsStation

/-! Station for operators on both layers, adapted from Bilayer.Reduction.Station. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Tile flat fill tops twist row)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

open Instrument

variable {L : ℕ} {B : Dots.Tile} {x y : Cell}

theorem skew_zero {F : Op (Vertex w.L)} (h : Fᴴ = -F) : (ev w.ψ F).re = 0 := by
  have he := congrArg Complex.re (ev_adjoint w.ψ F)
  rw [h,ev_neg,Complex.neg_re,Complex.conj_re] at he
  linarith

theorem pair_adj {i j : Vertex L} (h : i ≠ j) : (pair i j)ᴴ = pair i j := by
  simp only [pair,conjTranspose_add,conjTranspose_mul,herm]
  rw [(separate h.symm .x .x).eq,(separate h.symm .y .y).eq,(separate h.symm .z .z).eq]

theorem bond_column (w : World) (x y) (h : point w x ≠ point w y) (B) :
    full w (0,[x,y]) B = (ev w.ψ (link w x y * part w B .z)).re := by
  have he : part w (0,[x,y]) .z = link w x y := by
    have hh := draw_matching w [(x,y)]
    simp only [part,art,List.length_cons,List.length_nil,show Dots.twist 2 = 1 by simp [Dots.twist]]
    change (1:ℂ) • draw w (Dots.flat [(x,y)]) (Dots.fill [(x,y)].length (Dots.tops 0 .z)) = _
    rw [one_smul,hh]
    simp [chain]
  have hz (c) (hc : c = Dye.x ∨ c = Dye.y) : part w (0,[x,y]) c = 0 := by
    rcases hc with rfl|rfl <;> simp [part,art,Dots.row,Dots.tops,Dots.fill,draw]
  simp only [full,gram,he,hz .x (.inl rfl),hz .y (.inr rfl),conjTranspose_zero,zero_mul,
    Dots.empty_ev,Complex.zero_re,zero_add,link,pair_adj h]

theorem out_run {i : Vertex w.L} (a) (u : Stroke Cell) (hu : ∀ x ∈ u, i ≠ point w x.1) :
    Commute (spin i a) (run w u) := by
  induction u with
  | nil => simp [run]
  | cons x u ih =>
    rw [run]
    exact (separate (hu x List.mem_cons_self) _ _).mul_right
      (ih (fun y hy => hu _ (List.mem_cons_of_mem _ hy)))

theorem out_part {i : Vertex w.L} (a c) (hu : ∀ x ∈ B.2, i ≠ point w x) :
    Commute (spin i a) (part w B c) := by
  unfold part art
  apply Commute.smul_right
  generalize Dots.row _ _ _ = s
  induction s with
  | nil => simp [draw]
  | cons z l ih =>
    rw [draw]
    exact ((out_run a _ (fun _ h => hu _ (List.of_mem_zip h).1)).smul_right _).add_right ih

theorem remote {i j : Vertex w.L} (c)
    (hi : ∀ x ∈ B.2, i ≠ point w x) (hj : ∀ x ∈ B.2, j ≠ point w x) :
    Commute (pair i j) (part w B c) := by
  have hc a := (out_part a c hi).mul_left (out_part a c hj)
  exact ((hc .x).add_left (hc .y)).add_left (hc .z)

def field (w : World) (B : Dots.Tile) (i j : Vertex w.L) :=
  (ev w.ψ (pair i j * part w B .z)).re


end XY.Square.Layers.Both
