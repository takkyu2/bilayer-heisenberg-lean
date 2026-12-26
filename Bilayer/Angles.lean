module

public import Bilayer.Packet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # The two quadratures, exactly at finite window size -/

def angle (a : Bool) (p : ℝ) (x : Cell) := p * phase (axis a) x false
def cosine (a : Bool) (p : ℝ) (x : Cell) := Real.cos (angle a p x)
def sine (a : Bool) (p : ℝ) (x : Cell) := Real.sin (angle a p x)

variable {F : Finset Cell} {a : Bool}

theorem angle_pred (a : Bool) (p : ℝ) (x : Cell) :
    angle a p (x-unit a) = angle a p x - p := by
  cases a <;> simp [unit,angle,axis,phase] <;> ring

theorem cos_pred (a : Bool) (p : ℝ) (x : Cell) :
    cosine a p x * cosine a p (x-unit a) + sine a p x * sine a p (x-unit a) =
      Real.cos p := by
  rw [cosine,cosine,sine,sine,← Real.cos_sub,angle_pred,sub_sub_cancel]

theorem sin_pred (a : Bool) (p : ℝ) (x : Cell) :
    sine a p x * cosine a p (x-unit a) - cosine a p x * sine a p (x-unit a) =
      Real.sin p := by
  rw [cosine,cosine,sine,sine,← Real.sin_sub,angle_pred,sub_sub_cancel]

theorem quadrature_sq (hi : Set.InjOn (q P) F) (a : Bool) (p : ℝ) :
    (∑ r, place P F (cosine a p) r ^ 2) + (∑ r, place P F (sine a p) r ^ 2) =
      F.card := by
  rw [place_sum hi _ (fun _ z => z^2) (by simp),place_sum hi _ (fun _ z => z^2) (by simp),
    ← sum_add_distrib]
  simp [cosine,sine, Real.cos_sq_add_sin_sq]

theorem quadrature_dot (hi : Set.InjOn (q P) (spanSet F (unit a))) (p : ℝ) :
    let t := q P (unit a)
    let X := place P F (cosine a p)
    let Y := place P F (sine a p)
    (∑ r, X r * X (r-t)) + (∑ r, Y r * Y (r-t)) =
      (common F (unit a)).card * Real.cos p := by
  have hh (f : Cell → ℝ) := overlap_sum hi f f (fun _ => 1)
  simp only [mul_one] at hh
  dsimp only
  rw [hh,hh,← sum_add_distrib]
  simp only [cos_pred,sum_const,nsmul_eq_mul]

theorem diff_square (P : Period) (t : Cells P) (f : Cells P → ℝ) :
    (∑ r, diff t f r ^ 2) = 2 * (∑ r, f r ^ 2) - 2 * (∑ r, f r * f (r-t)) := by
  have he : (∑ r, f (r-t)^2) = ∑ r, f r ^ 2 :=
    Equiv.sum_comp (Equiv.subRight t) (fun r => f r ^ 2)
  simp only [diff,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,he]
  ring

theorem quadrature_energy (hi : Set.InjOn (q P) (spanSet F (unit a))) (p : ℝ) :
    let t := q P (unit a)
    let X := place P F (cosine a p)
    let Y := place P F (sine a p)
    (∑ r, diff t X r ^ 2) + (∑ r, diff t Y r ^ 2) =
      2 * ((F.card:ℝ) - (common F (unit a)).card * Real.cos p) := by
  dsimp only
  rw [diff_square,diff_square]
  have hd := quadrature_dot hi p
  dsimp only at hd
  linarith only [hd,quadrature_sq (hi.mono span_left) a p]

theorem quadrature_contact (hi : Set.InjOn (q P) (spanSet F (unit a))) (p : ℝ)
    (m : Cells P → ℝ) :
    let t := q P (unit a)
    let X := place P F (cosine a p)
    let Y := place P F (sine a p)
    (∑ r, diff t Y r * X r * m r) - (∑ r, diff t X r * Y r * m r) =
      Real.sin p * ∑ x ∈ common F (unit a), m (q P x) := by
  dsimp only
  rw [← sum_sub_distrib]
  have he (r b c d z : ℝ) : (b-c)*r*z - (r-d)*b*z = b*d*z-r*c*z := by ring
  simp only [diff,he]
  rw [sum_sub_distrib,overlap_sum hi,overlap_sum hi,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun x _ => by rw [← sub_mul,sin_pred]

end Bilayer.Response
