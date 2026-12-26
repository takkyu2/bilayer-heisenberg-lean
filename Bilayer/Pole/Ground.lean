module

public import Bilayer.Pole.Compare
public import Bilayer.Selection

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix ComplexOrder
set_option maxHeartbeats 800000

namespace Bilayer.Pole

open RP Translation XY.Square XY.Square.Mirror XY.Square.Poles XY.Square.Dots
open XY (Op ev ev_add ev_smul ev_one ev_scale quadratic_kernel ev_real_le_posSemidef)

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}

def shifted (u : Wave (box n g)) : Op (Vertex n) :=
  operator n g + ((-expectation g (changeBasis g u) : ℝ) : ℂ) • 1

theorem shifted_hermitian (u : Wave (box n g)) : (shifted u).IsHermitian := by
  unfold shifted
  refine (hermitian n g).add ?_
  simp [Matrix.IsHermitian]

theorem shifted_good (M : Wall n) (u : Wave (box n g)) : Good (divide M) (shifted u) :=
  (good M g).add (Good.scalar _ _)

theorem shifted_eval (u : Wave (box n g)) (v : XY.Wave (Vertex n)) :
    (ev v (shifted u)).re =
      expectation g v - expectation g (changeBasis g u)*XY.mass v := by
  simp only [shifted,ev_add,ev_smul,ev_one,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,expectation]
  ring

theorem shifted_psd (hu : Ground (box n g) u) : (shifted u).PosSemidef := by
  refine ev_real_le_posSemidef (shifted_hermitian _) fun v => ?_
  obtain ⟨w,rfl⟩ := surj n g v
  have he := ground_bottom hu w
  rw [residue_self] at he
  rw [shifted_eval,norm_eq,energy_eq,energy_eq,hu.1]
  linarith only [he]

theorem shifted_kernel (hu : Ground (box n g) u) : shifted u *ᵥ changeBasis g u = 0 := by
  apply (quadratic_kernel (shifted_psd hu)).mp
  rw [shifted_eval,norm_eq,hu.1,mul_one,sub_self]

theorem reflected_ground (M : Wall n) (hu : Ground (box n g) u) :
    ∃ w : Wave (box n g), changeBasis g w = (divide M).first (changeBasis g u) ∧
      Ground (box n g) w := by
  obtain ⟨w,hw⟩ := surj n g ((divide M).first (changeBasis g u))
  obtain ⟨x,hx⟩ := surj n g ((divide M).second (changeBasis g u))
  have hw' : mass w = 1 := by rw [← norm_eq,hw,Cut.first_mass,norm_eq,hu.1]
  have hx' : mass x = 1 := by rw [← norm_eq,hx,Cut.second_mass,norm_eq,hu.1]
  have he := reflected M g ((norm_eq u).trans hu.1)
  rw [← hw,← hx,energy_eq,energy_eq,energy_eq,hw',hx',hu.1] at he
  refine ⟨w,hw,hw',fun v hv => ?_⟩
  linarith only [he,hu.2 x hx',hu.2 v hv]

theorem changeBasis_scale (z : ℂ) (u : Wave (box n g)) :
    changeBasis g (z • u) = z • changeBasis g u := by
  funext σ
  simp only [changeBasis,Isolated.convertWave,Pi.smul_apply,smul_eq_mul]
  ring

/-- The phase used to make the packing positive may depend on the cut.
All single-state expectations are phase invariant. -/
theorem positive (M : Wall n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    ∃ v : XY.Wave (Vertex n), ((divide M).pack v).PosSemidef ∧ shifted u *ᵥ v = 0 ∧
      ∀ A : Op (Vertex n), ev (changeBasis g u) A = ev v A := by
  obtain ⟨w,hw,hw'⟩ := reflected_ground M hu
  obtain ⟨z,hz,hwu⟩ := box_unique hg hu hw'
  refine ⟨changeBasis g w,?_,?_,?_⟩
  · rw [hw,Cut.pack_first]
    exact left_pos _
  · rw [hwu,changeBasis_scale,Matrix.mulVec_smul,shifted_kernel hu,smul_zero]
  · intro A
    rw [hwu,changeBasis_scale,ev_scale,hz,one_pow,one_smul]

variable {M : Wall n} {A B : Op (Vertex n)}

theorem static (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ht : Twins (divide M) A B) :
    0 ≤ (ev (changeBasis g u) (A*B)).re := by
  obtain ⟨v,hp,_,he⟩ := positive M hg hu
  rw [he]
  exact ht.pos hp

theorem dynamic (hg : 0 ≤ g) (hu : Ground (box n g) u) {t : ℝ} (ht : 0 < t)
    (h : Twins (divide M) A B) :
    0 ≤ (ev (changeBasis g u) (B * (XY.filterOp (shifted u) t * A))).re := by
  obtain ⟨v,hp,hz,he⟩ := positive M hg hu
  rw [he]
  exact filter_pos (shifted_hermitian _) (shifted_good _ _) hp hz ht h

end Bilayer.Pole
