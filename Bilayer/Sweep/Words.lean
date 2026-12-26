module

public import Bilayer.Sweep.Symbol

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # A semantic invariant for propagating the observables
through either sweep.  The two masks record the commutation signs
against the single-site T and X, respectively. -/

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

structure Tracks (c : Chart P) (x y : ℕ) (r : ℝ) (A : Op P) : Prop where
  small : Small y
  tx (i : Pin) : Rel A (T (c i)) (x.testBit i.val)
  xt (i : Pin) : Rel A (X (c i)) (y.testBit i.val)
  val (v : Wave P) : A v (base P) = (r : ℂ) * v (paint c y)

theorem tracks_one (c : Chart P) : Tracks c 0 0 1 1 where
  small := by simp [Small]
  tx i := by simp [Rel,Commute.one_left]
  xt i := by simp [Rel,Commute.one_left]
  val v := by simp [paint_zero,one_apply_eq_self]


theorem Tracks.T_step (h : Tracks c x y r A) (i : Pin) :
    Tracks c x (y ^^^ bit i) r (A * T (c i)) where
  small := h.small.next i
  tx j := by
    simpa only [Bool.xor_false] using
      (h.tx j).mul (show Rel (T (c i)) (T (c j)) false from T_T _ _)
  xt j := by
    rw [Nat.testBit_xor,bit_test]
    exact (h.xt j).mul (tag_rel c i j)
  val v := by rw [mul_apply_eq_comp,h.val,T_apply,paint_step]

theorem Tracks.X_step (h : Tracks c x y r A) (i : Pin) :
    Tracks c (x ^^^ bit i) y (r * spin (paint c y (c i))) (A * X (c i)) where
  small := h.small
  tx j := by
    rw [Nat.testBit_xor,bit_test]
    exact (h.tx j).mul (site_rel c i j)
  xt j := by
    simpa only [Bool.xor_false] using
      (h.xt j).mul (show Rel (X (c i)) (X (c j)) false from X_X _ _)
  val v := by rw [mul_apply_eq_comp,h.val,X_apply,Complex.ofReal_mul,mul_assoc]

theorem Tracks.scale (h : Tracks c x y r A) (q : ℝ) :
    Tracks c x y (q*r) ((q : ℂ) • A) where
  small := h.small
  tx i := ((h.tx i).sym.scale _).sym
  xt i := ((h.xt i).sym.scale _).sym
  val v := by simp [h.val,mul_assoc]

def minus (b : Bool) (r : ℝ) := if b then -r else r

theorem Tracks.advance (h : Tracks c x y r A) (i j : Pin) :
    Tracks c (x ^^^ bit i) (y ^^^ bit i ^^^ bit j) (minus (y.testBit i.val) r)
      (A * edge (c i) (c j)) := by
  have hs : (spin (c i).2) * (r * spin (paint c y (c i))) = minus (y.testBit i.val) r := by
    rw [paint_at]
    cases (c i).2 <;> cases y.testBit i.val <;> simp [minus,spin]
  rw [edge,mul_smul_comm,R,← mul_assoc,← mul_assoc,← hs]
  exact ((((h.X_step i).T_step i).T_step j).scale _)

theorem Tracks.test (h : Tracks c x y r A) (i j : Pin) :
    Rel A (edge (c i) (c j)) (x.testBit i.val ^^ x.testBit j.val ^^ y.testBit i.val) := by
  rw [Bool.xor_comm _ (y.testBit _),← Bool.xor_assoc]
  exact (((h.xt i).right (h.tx i)).right (h.tx j)).scale _

theorem Tracks.base (h : Tracks c x y r A) :
    avg (vacuum P) A = if y = 0 then r else 0 := by
  rw [vacuum_avg,h.val]
  by_cases he : y = 0 <;> simp [vacuum,paint_eq _ h.small,he,paint_zero]


theorem track_XX (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Tracks c 3 0 (-1) (X (c 0) * X (c 1)) := by
  have hl := ((tracks_one c).X_step 0).X_step 1
  rw [one_mul,paint_zero,show (base P) (c 0) = false from h,show (base P) (c 1) = true from h'] at hl
  norm_num [spin] at hl
  exact hl

theorem track_TT (c : Chart P) : Tracks c 0 3 1 (T (c 0) * T (c 1)) := by
  have hl := ((tracks_one c).T_step 0).T_step 1
  rw [one_mul] at hl
  exact hl

theorem track_RR (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    Tracks c 3 3 (-1) (R (c 0) * R (c 1)) := by
  rw [R,R,mul_assoc,← mul_assoc (T _),
    (X_T (show c 1 ≠ c 0 from fun he => (by decide : (1 : Pin) ≠ 0) (c.injective he))).symm.eq,
    ← mul_assoc,← mul_assoc]
  exact ((track_XX h h').T_step 0).T_step 1

end Bilayer.Sweep
