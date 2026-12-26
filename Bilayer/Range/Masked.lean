module

public import Bilayer.Range.Word

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Matching the outer sweep to an observable in the new basis -/

structure Masked (c : Chart P) (x y : ℕ) (r : ℝ) (A : Op P) : Prop where
  track : Tracks c x y r A
  move : Motion c x y r A

theorem Motion.advance (h : Motion c x y r A) (i j : Pin) :
    Motion c (x ^^^ bit i) (y ^^^ bit i ^^^ bit j) (minus (y.testBit i.val) r)
      (A * edge (c i) (c j)) := by
  have hs : (spin (c i).2) * (r * spin (paint c y (c i))) = minus (y.testBit i.val) r := by
    rw [paint_at]
    cases (c i).2 <;> cases y.testBit i.val <;> simp [minus,spin]
  rw [edge,mul_smul_comm,R,← mul_assoc,← mul_assoc,← hs]
  exact ((((h.X_step i).T_step i).T_step j).scale _)


theorem Masked.advance (h : Masked c x y r A) (i j : Pin) :
    Masked c (x ^^^ bit i) (y ^^^ bit i ^^^ bit j) (minus (y.testBit i.val) r)
      (A * edge (c i) (c j)) :=
  ⟨h.track.advance i j,h.move.advance i j⟩

theorem motion_XX (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Motion c 3 0 (-1) (X (c 0) * X (c 1)) := by
  have hl := ((motion_one c).X_step 0).X_step 1
  rw [one_mul,paint_zero,show (base P) (c 0) = false from h,show (base P) (c 1) = true from h'] at hl
  norm_num [spin] at hl
  exact hl

theorem motion_TT (c : Chart P) : Motion c 0 3 1 (T (c 0) * T (c 1)) := by
  have hl := ((motion_one c).T_step 0).T_step 1
  rw [one_mul] at hl
  exact hl

theorem motion_RR (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Motion c 3 3 (-1) (R (c 0) * R (c 1)) := by
  rw [R,R,mul_assoc,← mul_assoc (T _),
    (X_T (show c 1 ≠ c 0 from fun he => (by decide : (1 : Pin) ≠ 0) (c.injective he))).symm.eq,
    ← mul_assoc,← mul_assoc]
  exact ((motion_XX h h').T_step 0).T_step 1


theorem masked_XX (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Masked c 3 0 (-1) (X (c 0) * X (c 1)) :=
  ⟨track_XX h h', motion_XX h h'⟩

theorem masked_TT (c : Chart P) : Masked c 0 3 1 (T (c 0) * T (c 1)) :=
  ⟨track_TT c, motion_TT c⟩

theorem masked_RR (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Masked c 3 3 (-1) (R (c 0) * R (c 1)) :=
  ⟨track_RR h h', motion_RR h h'⟩

end Bilayer.Range
