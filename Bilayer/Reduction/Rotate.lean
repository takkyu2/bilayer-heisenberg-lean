module

public import Bilayer.Reduction.Spins
public import XXZ.DotsRotate

/-! Spin rotations on the full two-layer spin space. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Pulse.Axis Pulse.Iso Time

set_option maxHeartbeats 800000
variable {n : ℕ}
variable {L : ℕ}

def Permutes (U : Op (Vertex L)) := IsGate U ∧ ∀ i j, act U (pair i j) = pair i j

theorem z_eq (i : Vertex L) : sz i = Neel.vertical i := by
  rw [sz_eq,Neel.vertical,two_smul,two_smul]

theorem phase_z {f : Vertex L → ℂ} (hf : ∀ i, ‖f i‖ = 1) (i) :
    act (Time.phases f) (sz i) = sz i := by
  rw [z_eq,Neel.vertical,two_smul,act_sub,act_add,phase_num hf,(phase_gate hf).one]

theorem turnXZ (L : ℕ) : ∃ U : Op (Vertex L), Permutes U ∧
    (∀ i, act U (spin i .z) = spin i .x) ∧
    (∀ i, act U (spin i .x) = -spin i .z) ∧
    (∀ i, act U (spin i .y) = spin i .y) := by
  let a := Real.sqrt (1/2)
  have ha : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  obtain ⟨R,hr⟩ := Neel.rotation (Vertex L) (show a^2+a^2=1 by linarith)
  have hs : Neel.sine a a = 1 := by unfold Neel.sine; nlinarith
  have hx (i) : act R (sx i) = -sz i := by
    rw [z_eq,show sx i = Neel.horizontal i from rfl,hr.x,hs,Neel.cosine,sub_self]
    simp
  have hz (i) : act R (sz i) = sx i := by
    rw [z_eq,hr.z,hs,Neel.cosine,sub_self]
    simp [Neel.horizontal,sx]
  let f (i : Vertex L) := (color L i:ℂ)
  have hf (i) : ‖f i‖ = 1 := by cases hi : i.2 <;> simp [f,color,Bilayer.sublatticeSign,hi]
  let P := Time.phases f
  have hp := phase_gate hf
  have h1 (i) : act P (sx i) = spin i .x := by
    rw [spin,sx,act_add,(phase_letter hf i).1,(phase_letter hf i).2,
      show conj (f i) = f i from Complex.conj_ofReal _,smul_add]
  have h2 (i) : act P (sy i) = f i • sy i := by
    rw [sy,act_sub,(phase_letter hf i).1,(phase_letter hf i).2,
      show conj (f i) = f i from Complex.conj_ofReal _,smul_sub]
  let U := P*(R*P)
  have hu : IsGate U := hp.mul (hr.gate.mul hp)
  have az (i) : act U (spin i .z) = spin i .x := by
    change act U (sz i) = _
    rw [act_comp,phase_z hf,act_comp,hz,h1]
  have ax (i) : act U (spin i .x) = -spin i .z := by
    have he : act P (spin i .x) = sx i := by
      rw [spin,act_smul,h1,spin,smul_smul,cunit,one_smul]
    rw [act_comp,he,act_comp,hx,show act P (-sz i) = -act P (sz i) by simp [act],
      phase_z hf,spin]
  have ay (i) : act U (spin i .y) = spin i .y := by
    have he : act P (spin i .y) = Complex.I • sy i := by
      rw [spin,act_smul,act_smul,h2,smul_smul (color L i:ℂ),show
        (color L i:ℂ) * f i = 1 from cunit i,one_smul]
    rw [act_comp,he,act_comp,act_smul,show act R (sy i) = sy i from hr.y i,
      act_smul,h2]
    rfl
  refine ⟨U,⟨hu,fun i j => ?_⟩,az,ax,ay⟩
  simp only [pair,act_add,hu.act_mul,ax,ay,az,neg_mul_neg]
  abel

theorem exchangeXZ (L : ℕ) : ∃ U : Op (Vertex L), Permutes U ∧
    ∀ i, act U (spin i .z) = spin i .x := by
  obtain ⟨U,h,hz,_⟩ := turnXZ L
  exact ⟨U,h,hz⟩

theorem turnXY (L : ℕ) : ∃ U : Op (Vertex L), Permutes U ∧
    (∀ i, act U (spin i .x) = spin i .y) ∧
    (∀ i, act U (spin i .y) = -spin i .x) ∧
    (∀ i, act U (spin i .z) = spin i .z) := by
  let f : Vertex L → ℂ := fun _ => Complex.I
  have hf (i) : ‖f i‖ = 1 := Complex.norm_I
  have hg := phase_gate hf
  have ax (i) : act (Time.phases f) (spin i .x) = spin i .y := by
    rw [spin,spin,act_smul,sx,act_add,(phase_letter hf i).1,(phase_letter hf i).2]
    simp only [f,Complex.conj_I,sy]
    module
  have ay (i) : act (Time.phases f) (spin i .y) = -spin i .x := by
    rw [spin,spin,act_smul,act_smul,sy,act_sub,(phase_letter hf i).1,(phase_letter hf i).2]
    simp only [f,Complex.conj_I,neg_smul,sub_neg_eq_add,← smul_add]
    rw [smul_comm (color L i:ℂ),smul_smul,Complex.I_mul_I,neg_one_smul]
    rfl
  have az (i) : act (Time.phases f) (spin i .z) = spin i .z := phase_z hf i
  refine ⟨_,⟨hg,fun i j => ?_⟩,ax,ay,az⟩
  simp only [pair,act_add,hg.act_mul,ax,ay,az,neg_mul_neg]
  abel

theorem exchangeXY (L : ℕ) : ∃ U : Op (Vertex L), Permutes U ∧
    ∀ i, act U (spin i .x) = spin i .y := by
  obtain ⟨U,h,hx,_⟩ := turnXY L
  exact ⟨U,h,hx⟩

end XY.Square.Layers
