module

public import Bilayer.Duplex.Pairs
public import Bilayer.Reduction.Floor
public import Bilayer.Reduction.Surface

/-! Recover the rung correlation in the same checkerboard basis as the finite Hamiltonian. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Bilayer (Rung)
open Bilayer.Order (C rungC binding)

def verticalCost (w : World) :=
  (ev w.ψ (link w (join 0 false) (join 0 true))).re

theorem translated_rung (w : World) (r : Rung w.L) :
    (ev w.ψ (pair (r,false) (r,true))).re = verticalCost w := by
  obtain ⟨x,rfl⟩ := Bilayer.wrap_onto w.L r
  have h := congrArg Complex.re ((Motion.translate w x).link_ev (join 0 false) (join 0 true))
  rw [drift_join,drift_join,add_zero] at h
  refine Eq.trans ?_ h
  simp only [link,point,vertex,project,select]
  cases Bilayer.shade (Bilayer.wrap w.L x)
  · rfl
  rw [pair_symm]
  rfl

theorem rung_entry (w : World) (r : Rung w.L) :
    (ev w.ψ (Bilayer.Pole.term (r,0))).re = verticalCost w / 4 - 1/4 := by
  have he : Bilayer.RP.displacement w.L 0 = 0 := rfl
  rw [Bilayer.Pole.term,Bilayer.Pole.firstSite,Bilayer.Pole.lastSite,he,sub_zero,
    pair_joint (by decide : false ≠ true),ev_smul,ev_sub,ev_one,w.normal,
    show (1:ℂ)/4 = ((1/4:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,translated_rung]
  ring

theorem vertical_corr (w : World) (r : Rung w.L) :
    C w.u (Bilayer.Order.src (r,0)) (Bilayer.Order.dst (r,0)) = verticalCost w / 12 := by
  have hp := Bilayer.Pole.term_value (g:=w.g) w.u (r,0)
  change (ev w.ψ (Bilayer.Pole.term (r,0))).re = _ at hp
  rw [rung_entry,w.ground.1] at hp
  have hs := (Bilayer.Order.isotropy w.nonneg w.ground
    (Bilayer.Order.across (P:=Bilayer.box w.L w.g) (r,0) (r,0))).2
  simp only [Bilayer.Order.src,Bilayer.Order.dst,Bilayer.RP.step_eq] at hs ⊢
  simp only [Bilayer.Pole.firstSite,Bilayer.Pole.lastSite] at hp
  change verticalCost w / 4 - 1/4 =
    Bilayer.swapCost w.u (r,false) (r-Bilayer.RP.displacement w.L 0,true)/2 - (1:ℝ)/2 at hp
  linarith! only [hs,hp]

theorem vertical_eq (w : World) : verticalCost w = -12 * rungC w.u := by
  have hh : rungC w.u = -verticalCost w / 12 := by
    apply mul_left_cancel₀ (Bilayer.Order.vol_pos (Bilayer.box w.L w.g)).ne'
    rw [rungC,Bilayer.Order.dirC_vol,Bilayer.Order.vol_cells]
    have he : (∑ r : Bilayer.Cells (Bilayer.box w.L w.g),
        C w.u (Bilayer.Order.src (r,0)) (Bilayer.Order.dst (r,0))) =
        ∑ _ : Bilayer.Cells (Bilayer.box w.L w.g), verticalCost w / 12 :=
      sum_congr rfl fun r _ => vertical_corr w r
    rw [he,Finset.sum_const,card_univ,nsmul_eq_mul]
    ring
  linarith

def energy (w : World) (g : ℝ) := target w + 3/4 * g * rungC w.u

theorem energy_eq (w : World) (h : 0 < w.L) :
    energy w w.g = binding w.u / 2 := by
  rw [energy,Bilayer.Order.binding_corr h w.nonneg w.ground,target_eq]
  ring

theorem floor_energy {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Bilayer.Wave (Bilayer.box n g),
      ∀ hu : Bilayer.Ground (Bilayer.box n g) u,
      0.33438925 + 0.0287725 * g ≤ energy ⟨n,g,u,hg,hu⟩ g := by
  filter_upwards [Bilayer.Field.lower hg,eventually_gt_atTop 0] with n h hn u hu
  let w : World := ⟨n,g,u,hg,hu⟩
  change 0.33438925 + 0.0287725 * g ≤ energy w w.g
  rw [energy_eq w hn]
  change _ ≤ binding u / 2
  have hv := h u hu
  unfold Bilayer.Field.base at hv
  linarith only [hv]

end XY.Square.Layers.Both
