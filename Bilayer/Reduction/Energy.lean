module

public import Bilayer.Reduction.Near
public import Bilayer.Reduction.Incident
public import Bilayer.Resolution.Pole

/-! Identify the energy target with three times the directional correlation. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (term joint firstSite lastSite)
open Bilayer.Order (C planeC dirC binding rungC)
open Bilayer (Rung)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}

theorem primitive (w : World) (d : Bool) :
    (ev w.ψ (link w 0 (step d))).re = -4 * target w := by
  have h : (ev w.ψ (link w 0 (step true))).re = -4*target w := by unfold target; ring
  cases d
  · exact (congrArg Complex.re ((Motion.diagonal w).link_ev 0 (step false))).symm.trans h
  exact h

theorem displaced (w : World) (r : Rung w.L) (d : Bool) :
    (ev w.ψ (Bilayer.Pole.joint (lower r) (lower (r+Bilayer.lattice w.L d)))).re = -target w - 1/4 := by
  have hc : (lower r).2 ≠ (lower (r+Bilayer.lattice w.L d)).2 := by
    simp only [lower,Bilayer.change_shade (Bilayer.tone_lattice _ _)]
    cases Bilayer.shade r <;> decide
  have he : (ev w.ψ (pair (lower r) (lower (r+Bilayer.lattice w.L d)))).re = -4 * target w := by
    obtain ⟨x,rfl⟩ := Bilayer.wrap_onto w.L r
    have hh := (congrArg Complex.re ((Motion.translate w x).link_ev 0 (step d))).trans (primitive w d)
    simpa only [Dots.plus,add_zero,link,point,vertex,lower,map_add,plus_step] using hh
  rw [pair_joint hc,ev_smul,ev_sub,ev_one,w.normal,show (1:ℂ)/4 = ((1/4:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,Complex.sub_re,Complex.ofReal_re,he]
  ring

theorem oriented (w : World) (r : Rung w.L) (d b : Bool) :
    (ev w.ψ (Bilayer.Pole.joint (r,b) (r+Bilayer.lattice w.L d,!b))).re = -target w - 1/4 := by
  have h := displaced w r d
  simp only [lower,Bilayer.change_shade (Bilayer.tone_lattice _ _)] at h
  by_cases he : b = Bilayer.shade r
  · rwa [he]
  have hu := (move_pair (switch w.L) (r,Bilayer.shade r)
    (r+Bilayer.lattice w.L d,!Bilayer.shade r)).expectation w.ψ
  rw [w.swap_layers] at hu
  have hb : b = !Bilayer.shade r := by revert he; cases b <;> cases Bilayer.shade r <;> decide
  rw [hb]
  exact (congrArg Complex.re hu).trans h

theorem direction (w : World) (r : Rung w.L) {k : Fin 5} (hk : k ≠ 0) :
    (ev w.ψ (Bilayer.Pole.term (r,k))).re = -target w - 1/4 := by
  have hp (d : Bool) : (ev w.ψ (Bilayer.Pole.joint (r,false) (r-Bilayer.lattice w.L d,true))).re =
      -target w - 1/4 := by
    rw [Bilayer.Pole.joint_symm]
    simpa only [sub_add_cancel,Bool.not_true] using oriented w (r-Bilayer.lattice w.L d) d true
  have hm (d : Bool) : (ev w.ψ (Bilayer.Pole.joint (r,false) (r-(-Bilayer.lattice w.L d),true))).re =
      -target w - 1/4 := by
    rw [sub_neg_eq_add]
    exact oriented w r d false
  simp only [Bilayer.Pole.term,Bilayer.Pole.firstSite,Bilayer.Pole.lastSite]
  fin_cases k
  · contradiction
  · exact hp false
  · exact hp true
  · have hh : Bilayer.RP.displacement w.L 3 = -Bilayer.lattice w.L false :=
      (Bilayer.RP.step_eq w.L w.g 3).symm.trans (Bilayer.box_step_3 w.L w.g)
    exact (congrArg (fun t => (ev w.ψ (Bilayer.Pole.joint (r,false) (r-t,true))).re) hh).trans (hm false)
  · have hh : Bilayer.RP.displacement w.L 4 = -Bilayer.lattice w.L true :=
      (Bilayer.RP.step_eq w.L w.g 4).symm.trans (Bilayer.box_step_4 w.L w.g)
    exact (congrArg (fun t => (ev w.ψ (Bilayer.Pole.joint (r,false) (r-t,true))).re) hh).trans (hm true)

theorem nearest_eq (w : World) (r : Rung w.L) {k : Fin 5} (hk : k ≠ 0) :
    C w.u (Bilayer.Order.src (r,k)) (Bilayer.Order.dst (r,k)) = -target w / 3 := by
  have hp := Bilayer.Pole.term_value (g:=w.g) w.u (r,k)
  change (ev w.ψ (Bilayer.Pole.term (r,k))).re = _ at hp
  rw [direction w r hk,w.ground.1] at hp
  have hs := (Bilayer.Order.isotropy w.nonneg w.ground
    (Bilayer.Order.across (P:=Bilayer.box w.L w.g) (r,k) (r,k))).2
  simp only [Bilayer.Order.src,Bilayer.Order.dst,Bilayer.RP.step_eq] at hs ⊢
  simp only [Bilayer.Pole.firstSite,Bilayer.Pole.lastSite] at hp
  change -target w - 1/4 =
    Bilayer.swapCost w.u (r,false) (r-Bilayer.RP.displacement w.L k,true)/2 - (1:ℝ)/2 at hp
  linarith! only [hs,hp]

theorem direction_eq (w : World) {k : Fin 5} (hk : k ≠ 0) :
    dirC w.u k = target w / 3 := by
  apply mul_left_cancel₀ (Bilayer.Order.vol_pos (Bilayer.box w.L w.g)).ne'
  rw [Bilayer.Order.dirC_vol,Bilayer.Order.vol_cells]
  have he : (∑ r : Bilayer.Cells (Bilayer.box w.L w.g),
      C w.u (Bilayer.Order.src (r,k)) (Bilayer.Order.dst (r,k))) =
      ∑ _ : Bilayer.Cells (Bilayer.box w.L w.g), -target w / 3 :=
    sum_congr rfl fun r _ => nearest_eq w r hk
  rw [he]
  rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  ring

theorem target_eq (w : World) : target w = 3 * planeC w.u := by
  rw [Bilayer.Order.planeC,Bilayer.Order.vert,Bilayer.Order.horiz,
    direction_eq w (by decide : (1:Fin 5) ≠ 0),direction_eq w (by decide : (2:Fin 5) ≠ 0),
    direction_eq w (by decide : (3:Fin 5) ≠ 0),direction_eq w (by decide : (4:Fin 5) ≠ 0)]
  ring

end XY.Square.Layers
