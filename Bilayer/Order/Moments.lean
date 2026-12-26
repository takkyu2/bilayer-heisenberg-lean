module

public import Bilayer.Order.Kernel

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # The finite-volume zeroth, first and second moment identities -/

theorem id_inv {I : Type} : Function.Involutive (@id I) := fun _ => rfl

theorem flip_inv : Function.Involutive (flipM (n:=n)) := fun _ => rfl

theorem unflip (u : Wave (box n g)) (w : Mode n → ℝ) (h : ∀ p, w (flipM p) = w p) :
    ∑ p, w p * structureF u p = ∑ p, w p * intensity u p := by
  have he : (∑ p, w p * intensity u (flipM p)) = ∑ p, w p * intensity u p := by
    refine Fintype.sum_equiv flip_inv.toPerm _ _ fun p => ?_
    simp only [Function.Involutive.coe_toPerm,h]
  simp only [structureF,← mul_div_assoc,← sum_div,mul_add,sum_add_distrib,he]
  ring

theorem zeroth {u : Wave (box n g)} (hu : mass u = 1) :
    ∑ p, structureF u p = vol (box n g) / 4 := by
  have he := unflip u (fun _ => 1) (fun _ => rfl)
  simp only [one_mul] at he
  rw [he]
  simp only [← shifted_id,shifted_sum u id_inv id_inv,id_eq]
  have hz (i : Mode n) : C u i i = 1/4 := C_diag hu i
  simp only [hz,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rfl

theorem first_rung (u : Wave (box n g)) :
    ∑ p, parityM p * structureF u p = vol (box n g) * rungC u := by
  rw [unflip u parityM flip_parity]
  have h := shifted_sum u id_inv rung_inv
  have hh : (∑ i : Mode n, C u i (rung i)) = -(vol (box n g) * rungC u) := by
    have he := nbr_sum u 0
    simp only [nbr_zero] at he
    exact he
  simp only [id_eq,hh,shifted_rung,neg_mul,sum_neg_distrib] at h
  linarith

@[simp] theorem flip_y (p : Mode n) : yVal (flipM p) = yVal p := by
  rw [yVal,flip_zeta,flip_parity,yVal]

theorem first (u : Wave (box n g)) :
    ∑ p, yVal p * structureF u p = vol (box n g) * (4 * planeC u + rungC u) := by
  rw [unflip u yVal flip_y]
  have k (d : Fin 5) : (∑ p, shifted u id (hop g d) p) = -(vol (box n g) * dirC u d) :=
    (shifted_sum u id_inv (hop_inv g d)).trans (nbr_sum u d)
  have h := sum_congr (s₁:=univ) rfl (fun d _ => k d)
  rw [sum_comm,Fin.sum_univ_five (f:=fun d => -(vol (box n g) * dirC u d))] at h
  simp only [shifted_hopR,shifted_id,neg_mul,sum_neg_distrib] at h
  unfold planeC horiz vert rungC
  linarith

theorem second_eq (u : Wave (box n g)) :
    ∑ p, yVal p ^ 2 * structureF u p = vol (box n g) * second u := by
  rw [unflip u (fun p => yVal p ^ 2) (by intro p; rw [flip_y])]
  have h := sum_congr (s₁:=univ) rfl (fun d _ => sum_congr (s₁:=univ) rfl
    (fun e _ => shifted_sum u (hop_inv g d) (hop_inv g e)))
  have h₁ := sum3 (fun p d e => shifted u (hop g d) (hop g e) p)
  have h₂ := sum3 (fun i d e => C u (hop (n:=n) g d i) (hop g e i))
  rw [← h₁,← h₂] at h
  simp only [shifted_second] at h
  rw [second,mul_div_cancel₀ _ (vol_pos _).ne']
  exact h

/-- Quadratic filters in the full adjacency eigenvalue,
with separately chosen linear planar and vertical parts. -/
def filterW (b c d z s : ℝ) := (4*z+s)^2 + b*(4*z) + c*s + d

theorem filter_eq {u : Wave (box n g)} (hu : mass u = 1) (b c d : ℝ) :
    (∑ p, filterW b c d (zeta p) (parityM p) * structureF u p) =
      vol (box n g) * (second u + 4*b*planeC u + c*rungC u + d/4) := by
  have he (p : Mode n) :
      filterW b c d (zeta p) (parityM p) * structureF u p =
      yVal p ^ 2 * structureF u p + b * (yVal p * structureF u p) +
      (c-b) * (parityM p * structureF u p) + d * structureF u p := by
    unfold filterW yVal; ring
  simp only [he,sum_add_distrib,← mul_sum,second_eq,first,first_rung,zeroth hu]
  ring

theorem filter_lower (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (b c d : ℝ) :
    vol (box n g) * ((40+4*b)*planeC u + (10+c)*rungC u + d/4 - 35/12) ≤
      ∑ p, filterW b c d (zeta p) (parityM p) * structureF u p := by
  rw [filter_eq hu.1]
  apply mul_le_mul_of_nonneg_left _ (vol_pos _).le
  linarith [avg_star hn hg hu]

end Bilayer.Order
