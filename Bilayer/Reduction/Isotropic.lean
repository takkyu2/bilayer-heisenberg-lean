module

public import Bilayer.Reduction.Rotate
public import Bilayer.Reduction.Fixed
public import Bilayer.Pole.Pulse

/-! Isotropy of every energy moment for the physical two-layer state. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (surj norm_eq changeBasis changeBasis_scale energy_eq shifted)
open Dots (Dye)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {U : Op (Vertex w.L)}

theorem rotation_operator (hu : Permutes U) :
    act U (Bilayer.Pole.operator w.L w.g) = Bilayer.Pole.operator w.L w.g := by
  simp only [Bilayer.Pole.operator,act_sum,Bilayer.Pole.term,
    pair_joint (i:=Bilayer.Pole.firstSite _) (j:=Bilayer.Pole.lastSite _)
      (by simp [Bilayer.Pole.firstSite,Bilayer.Pole.lastSite]),
    act_smul,act_sub,hu.2,hu.1.one]

theorem rotation (hu : Permutes U) (A : Op (Vertex w.L)) :
    ev w.ψ (act U A) = ev w.ψ A := by
  obtain ⟨v,hv⟩ := surj w.L w.g (U *ᵥ w.ψ)
  have hv' : Bilayer.mass v = 1 := by rw [← norm_eq v,hv,act_norm hu.1,w.normal]
  have he : Bilayer.Pole.expectation w.g (changeBasis w.g v) =
      Bilayer.Pole.expectation w.g (changeBasis w.g w.u) := by
    rw [hv,Bilayer.Pole.expectation,ev_post,show Uᴴ * _ * U = _ from rotation_operator hu]
    rfl
  rw [energy_eq,energy_eq,hv',w.ground.1] at he
  have h' : Bilayer.Ground _ v :=
    ⟨hv',fun x hx => by linarith only [he,w.ground.2 x hx]⟩
  obtain ⟨c,hc,rfl⟩ := Bilayer.box_unique w.nonneg w.ground h'
  rw [changeBasis_scale] at hv
  rw [act,← ev_post,← hv,ev_scale,hc,one_pow,one_smul]
  rfl

theorem rotated_power (hu : Permutes U) (k : ℕ) :
    act U (Bilayer.Pole.shifted w.u ^ k) = Bilayer.Pole.shifted w.u ^ k := by
  have h : act U (Bilayer.Pole.shifted w.u) = Bilayer.Pole.shifted w.u := by
    rw [Bilayer.Pole.shifted,act_add,rotation_operator hu,act_smul,hu.1.one]
  induction k with
  | zero => rw [pow_zero,hu.1.one]
  | succ k ih => rw [pow_succ,hu.1.act_mul,ih,h]

def spectral (w : World) (i j : Vertex w.L) (k : ℕ) (a : Dye) :=
  (ev w.ψ (spin i a * (Bilayer.Pole.shifted w.u ^ k * spin j a))).re

theorem spectral_z (w : World) (i j : Vertex w.L) (k : ℕ) :
    spectral w i j k .z = 4 * Bilayer.Dynamic.data w.u i j k := by
  have he (r : Vertex w.L) : Bilayer.Pole.field (Bilayer.Pole.pulse r) = spin r .z := by
    simp only [Bilayer.Pole.field,Bilayer.Pole.pulse]
    rw [Finset.sum_eq_single r]
    · simp only [ite_true,Complex.ofReal_one,one_smul]; rfl
    · intro s _ hs
      rw [ite_eq_right hs,Complex.ofReal_zero,zero_smul]
    · simp
  have hh := Bilayer.Pole.pulse_readout w.ground.1 k i j
  rw [he,he] at hh
  exact hh

theorem spectral_axis (w : World) (i j : Vertex w.L) (k : ℕ) (a : Dye) :
    spectral w i j k a = 4 * Bilayer.Dynamic.data w.u i j k := by
  have hx : spectral w i j k .z = spectral w i j k .x := by
    obtain ⟨U,h,he⟩ := exchangeXZ w.L
    rw [spectral,← rotation (w:=w) h,h.1.act_mul,h.1.act_mul,rotated_power (w:=w) h,he,he]
    rfl
  have hy : spectral w i j k .x = spectral w i j k .y := by
    obtain ⟨U,h,he⟩ := exchangeXY w.L
    rw [spectral,← rotation (w:=w) h,h.1.act_mul,h.1.act_mul,rotated_power (w:=w) h,he,he]
    rfl
  cases a
  · exact hx.symm.trans (spectral_z w i j k)
  · exact hy.symm.trans (hx.symm.trans (spectral_z w i j k))
  exact spectral_z w i j k

end XY.Square.Layers
