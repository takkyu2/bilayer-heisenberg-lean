module

public import Bilayer.Order.Dressed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # A bulk variational bound with independently tunable angles -/

def vol (P : Period) : ℝ := Fintype.card (Site P)

theorem vol_pos (P : Period) : 0 < vol P := by
  unfold vol; positivity

theorem vol_cells (P : Period) : vol P = (Fintype.card (Cells P) : ℝ) * 2 := by
  simp [vol,Site]

def binding (u : Wave P) : ℝ := -physical 1 P u / vol P

theorem binding_eq {u : Wave P} (hu : mass u = 1) :
    vol P * binding u = weight P / 4 - energy P u / 2 := by
  rw [binding,mul_div_cancel₀ _ (vol_pos P).ne',physical,hu]
  ring

theorem variational (h : Large P 2) {u : Wave P} (hu : Ground P u)
    (x : Fin 5 → Angle) :
    (∑ d, P.w d * gain x d) / 2 ≤ binding u := by
  have h₁ : energy P (dressed x) = ∑ _ : Cells P, ∑ d, P.w d * (1/2 - 2 * gain x d) :=
    sum_congr rfl fun r _ => sum_congr rfl fun d _ =>
      congrArg (P.w d * ·) (dressed_swap x h (r,d))
  apply le_of_mul_le_mul_left _ (vol_pos P)
  rw [binding_eq hu.1]
  calc
    _ = weight P / 4 - energy P (dressed x) / 2 := by
      rw [vol_cells,h₁,weight]
      simp only [mul_sub,← mul_div_assoc,mul_one,sum_sub_distrib,← sum_div,
        sum_const,card_univ,nsmul_eq_mul]
      simp_rw [show ∀ d, P.w d * (2 * gain x d) = 2 * (P.w d * gain x d)
        from fun _ => mul_left_comm ..]
      rw [← mul_sum]
      ring
    _ ≤ _ := by linarith [hu.2 (dressed x) (dressed_mass x)]

def tune (t : ℝ) : Angle where
  a := 1 / Real.sqrt (1+t^2)
  b := t / Real.sqrt (1+t^2)
  norm := by
    rw [div_pow,div_pow,← add_div,Real.sq_sqrt (by positivity),one_pow,div_self (by positivity)]

theorem tune_c (t : ℝ) : (tune t).c = (1-t^2)/(1+t^2) := by
  simp only [Angle.c,tune,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  ring

theorem tune_s (t : ℝ) : (tune t).s = 2*t/(1+t^2) := by
  simp only [Angle.s,tune]
  rw [← mul_div_assoc (2:ℝ) 1,mul_one,div_mul_div_comm,← pow_two,Real.sq_sqrt (by positivity)]

def uniformGain (t : ℝ) := ((tune t).c^8 + 2 * (tune t).s * (tune t).c^4)/8

theorem gain_const (t : ℝ) (d : Fin 5) :
    gain (fun _ => tune t) d = 2 * uniformGain t := by
  simp only [gain,others,prod_const,card_erase_of_mem (mem_univ d),card_univ,
    Fintype.card_fin,uniformGain]
  norm_num
  ring

theorem weight_sum (hn : 0 < n) (hg : 0 ≤ g) : (∑ d, (box n g).w d) = 4+g := by
  simp [Fin.sum_univ_five,box,cost,hn.ne',max_eq_left hg]
  ring

theorem variational_uniform (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (t : ℝ) : (4+g) * uniformGain t ≤ binding u := by
  have h := variational (simple_box hn) hu (fun _ => tune t)
  simp only [gain_const,← sum_mul,weight_sum hn hg] at h
  linarith

theorem variational_152341 (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) : (4+g) * (152341/1000000) ≤ binding u := by
  apply le_trans _ (variational_uniform hn hg hu (3/28))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num [uniformGain,tune_c,tune_s]

end Bilayer.Order
