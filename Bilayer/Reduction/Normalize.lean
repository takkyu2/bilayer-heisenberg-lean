module

public import Bilayer.Reduction.Shapes
public import XXZ.DotsNormalize

/-! Adapt the operator identities in XXZ.DotsNormalize to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus direct third Mark Trace place insertMark normal place_distinct normal_sorted coeff pow_re)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

variable {p : ℕ → Cell}

theorem ink_times (w) (x a b) (h : a ≠ b) :
    ink w x a * ink w x b =
      Complex.I ^ (if direct a b then 1 else 3 : ℕ) • ink w x (third a b) := by
  rw [ink,ink,times _ _ _ h]
  split
  · simp [ink]
  · rw [pow_succ,Complex.I_sq,neg_one_mul]

theorem insert_run (hp : Function.Injective p) (a : Mark) (u : Dots.Trace) :
    ∀ᶠ w in large, ink w (p a.1) a.2 * run w (place p u) =
      Complex.I ^ (insertMark a u).1 • run w (place p (insertMark a u).2) := by
  induction u with
  | nil => simp [insertMark,place,run,ink]
  | cons b u ih =>
    have he (w : World) (a : Mark) (l) :
        run w (place p (a::l)) = ink w (p a.1) a.2 * run w (place p l) := rfl
    simp only [insertMark,cond_eq_ite,Nat.beq_eq,Nat.ble_eq,beq_iff_eq]
    by_cases h : a.1 = b.1
    · apply Eventually.of_forall
      intro w
      rw [ite_eq_left h,he,← Matrix.mul_assoc,h]
      split
      · rename_i h'
        rw [h',ink,sq,one_mul,pow_zero,one_smul]
      · rename_i h'
        rw [ink_times w _ _ _ h',Matrix.smul_mul]
        rfl
    filter_upwards [apart (hp.ne h),ih] with w hw h'
    rw [ite_eq_right h]
    split
    · rw [he,he _ a,he,pow_zero,one_smul]
    · rw [he,← Matrix.mul_assoc,show ink w (p a.1) a.2 * ink w (p b.1) b.2 =
          ink w (p b.1) b.2 * ink w (p a.1) a.2 from separate hw _ _,
        Matrix.mul_assoc,h',Matrix.mul_smul]
      rfl

theorem normalize (hp : Function.Injective p) (u : Dots.Trace) :
    ∀ᶠ w in large, run w (place p u) =
      Complex.I ^ (normal u).1 • run w (place p (normal u).2) := by
  induction u with
  | nil => simp [normal]
  | cons a u ih =>
    filter_upwards [ih,insert_run hp a (normal u).2] with w hw h'
    change ink w (p a.1) a.2 * run w (place p u) = _
    rw [hw,Matrix.mul_smul,h',smul_smul,← pow_add]; rfl

theorem im_zero (hp : Function.Injective p) (u : Dots.Trace) :
    ∀ᶠ w in large, (ev w.ψ (run w (place p (normal u).2))).im = 0 := by
  filter_upwards [run_real _ (place_distinct hp (normal_sorted u))] with w hw
  have he := congrArg Complex.im (ev_adjoint w.ψ (run w (place p (normal u).2)))
  rw [hw,Complex.conj_im] at he
  exact eq_zero_of_neg_eq he.symm

def read (p : ℕ → Cell) (w : World) (u : Dots.Trace) := (ev w.ψ (run w (place p u))).re

theorem normal_real (hp : Function.Injective p) (n : ℕ) (u : Dots.Trace) :
    ∀ᶠ w in large, (ev w.ψ (Complex.I ^ n • run w (place p u))).re =
      (Dots.coeff (n+(normal u).1):ℝ) * read p w (normal u).2 := by
  filter_upwards [normalize hp u,im_zero hp u] with w hw h'
  rw [hw,smul_smul,← pow_add,ev_smul,Complex.mul_re,pow_re,h',mul_zero,sub_zero]
  rfl

end XY.Square.Layers
