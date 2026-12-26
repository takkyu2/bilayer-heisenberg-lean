module

public import Bilayer.Reduction.Pairs
public import XXZ.DotsStation

/-! Adapt the operator identities in XXZ.DotsStation to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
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

theorem out_part {i : Vertex w.L} (a) (hu : ∀ x ∈ B.2, i ≠ point w x) :
    Commute (spin i a) (part w B .z) := by
  unfold part art
  apply Commute.smul_right
  generalize Dots.row _ _ _ = s
  induction s with
  | nil => simp [draw]
  | cons z l ih =>
    rw [draw]
    exact ((out_run a _ (fun _ h => hu _ (List.of_mem_zip h).1)).smul_right _).add_right ih

theorem outside {i j : Vertex w.L} (hij : i ≠ j)
    (hi : ∀ x ∈ B.2, i ≠ point w x) (hj : ∀ x ∈ B.2, j ≠ point w x)
    (ha : (part w B .z)ᴴ = -part w B .z) :
    (ev w.ψ (pair i j * part w B .z)).re = 0 := by
  have hc a := (out_part a hi).mul_left (out_part a hj)
  have hh : Commute (pair i j) (part w B .z) :=
    ((hc .x).add_left (hc .y)).add_left (hc .z)
  apply skew_zero
  rw [conjTranspose_mul,ha,pair_adj hij,neg_mul,hh.eq]

theorem ground_skew {F : Op (Vertex w.L)} (h : Fᴴ = -F) :
    (ev w.ψ (Bilayer.Pole.operator w.L w.g * F)).re = 0 := by
  have hh : (Bilayer.Pole.shifted w.u)ᴴ = Bilayer.Pole.shifted w.u :=
    Bilayer.Pole.shifted_hermitian w.u
  have hk : Bilayer.Pole.shifted w.u *ᵥ w.ψ = 0 := Bilayer.Pole.shifted_kernel w.ground
  have he : (ev w.ψ (Bilayer.Pole.shifted w.u * F)).re = 0 := by
    rw [← br_ev,← mulVec_mulVec,← hh,← br_adj,hk]
    simp [br]
  rw [Bilayer.Pole.shifted,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,ev_add,
    Complex.add_re,ev_smul,Complex.re_ofReal_mul,skew_zero h,mul_zero,add_zero] at he
  exact he

open Bilayer.Pole (Bond amount firstSite lastSite)

def probe (w : World) (F : Op (Vertex w.L)) (e : Bond w.L) : ℝ :=
  (ev w.ψ (pair (firstSite e) (lastSite e) * F)).re

theorem stationary {F : Op (Vertex w.L)} (h : Fᴴ = -F) :
    (∑ e : Bond w.L, amount w.g e * probe w F e) = 0 := by
  have he := ground_skew h
  rw [Bilayer.Pole.operator,Finset.sum_mul,ev_sum,Complex.re_sum] at he
  have hv (e : Bond w.L) :
      (ev w.ψ (((amount w.g e : ℂ) • Bilayer.Pole.term e) * F)).re =
        (1/4:ℝ) * (amount w.g e * probe w F e) := by
    rw [Bilayer.Pole.term, pair_joint (by simp [firstSite,lastSite]), Matrix.smul_mul,
      Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,ev_smul,ev_smul,ev_sub,
      Complex.re_ofReal_mul,show (1:ℂ)/4 = ((1/4:ℝ):ℂ) by norm_num,
      Complex.re_ofReal_mul,Complex.sub_re,skew_zero h,sub_zero]
    unfold probe
    ring
  simp only [hv,← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end XY.Square.Layers
