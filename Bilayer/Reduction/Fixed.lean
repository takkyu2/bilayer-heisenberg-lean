module

public import Bilayer.Reduction.World

/-! A symmetry of the two-layer matrix fixes the Marshall state.
The phase is pinned by passing to the componentwise absolute value. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex changeBasis operator energy_eq norm_eq surj changeBasis_scale)
open Bilayer.Translation (marshall marshall_energy marshall_mass)

variable {n : ℕ} {g : ℝ}

theorem abs_entry (u : Bilayer.Wave (Bilayer.box n g)) (σ : Config (Vertex n)) :
    changeBasis g (marshall u) σ = (‖changeBasis g u σ‖ : ℂ) := by
  let e := Equiv.refl (Vertex n)
  have he : changeBasis g (marshall u) σ = (‖u (Bilayer.Isolated.bits (P:=Bilayer.box n g) e σ)‖ : ℂ) := by
    unfold changeBasis Bilayer.Isolated.convertWave marshall
    rw [Complex.ofReal_mul,← mul_assoc,← _root_.sq,← Complex.ofReal_pow,Bilayer.Translation.parity_sq,
      Complex.ofReal_one,one_mul]
  rw [he]
  have h := Bilayer.Isolated.sq_eq (P:=Bilayer.box n g) e u σ
  change ‖changeBasis g u σ‖ ^ 2 = _ at h
  congr 1
  nlinarith only [h,norm_nonneg (changeBasis g u σ), norm_nonneg (u (Bilayer.Isolated.bits (P:=Bilayer.box n g) e σ))]

variable (w : World)

theorem World.absolute : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ σ, (‖w.ψ σ‖ : ℂ) = z * w.ψ σ := by
  have h : Bilayer.Ground _ (marshall w.u) :=
    ⟨(marshall_mass w.u).trans w.ground.1, fun v hv => (marshall_energy w.u).trans (w.ground.2 v hv)⟩
  obtain ⟨z,hz,he⟩ := Bilayer.box_unique w.nonneg w.ground h
  refine ⟨z,hz,fun σ => ?_⟩
  rw [World.ψ,← abs_entry,he,changeBasis_scale]
  rfl

theorem World.fixed (e : Equiv.Perm (Vertex w.L))
    (h : MovesOp e (operator w.L w.g) (operator w.L w.g)) :
    move e w.ψ = w.ψ := by
  obtain ⟨v,hv⟩ := surj w.L w.g (move e w.ψ)
  have hv' : Bilayer.mass v = 1 := by rw [← norm_eq v,hv,move_mass,w.normal]
  have he : Bilayer.Pole.expectation w.g (changeBasis w.g v) =
      Bilayer.Pole.expectation w.g (changeBasis w.g w.u) := by
    rw [hv]
    exact congrArg Complex.re (h.expectation w.ψ)
  rw [energy_eq,energy_eq,hv',w.ground.1] at he
  have h' : Bilayer.Ground _ v :=
    ⟨hv',fun x hx => by linarith only [he,w.ground.2 x hx]⟩
  obtain ⟨c,hc,rfl⟩ := Bilayer.box_unique w.nonneg w.ground h'
  rw [changeBasis_scale] at hv
  obtain ⟨z,hz,hz'⟩ := w.absolute
  funext σ
  apply mul_left_cancel₀ (norm_pos_iff.mp (hz.symm ▸ zero_lt_one : (0:ℝ) < ‖z‖))
  change z * w.ψ (σ ∘ e) = _
  rw [← hz',← hz']
  change (‖move e w.ψ σ‖ : ℂ) = _
  rw [← hv,Pi.smul_apply,smul_eq_mul,norm_mul,hc,one_mul]
  rfl

end XY.Square.Layers
