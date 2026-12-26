module

public import Bilayer.Cert.Form

@[expose] public section
noncomputable section

namespace Bilayer.Cert
open Finset


theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit]

theorem val_mul (i : ℤ) : (unit:ℝ) * val i = i := mul_div_cancel₀ _ unit_pos.ne'
theorem poly_mul (s : List ℤ) (x : ℝ) : (unit:ℝ) * poly s x = horner x s :=
  mul_div_cancel₀ _ unit_pos.ne'

namespace Row
variable (q : Row)

def weight (z s : ℝ) :=
  (4*z+s)^2 + val q.b * (4*z) + val q.c * s + val q.d + val q.cross * (4*z*s)
def tangent (z : ℝ) := 2*(1+z)*val q.h + val q.r

def Upper : Prop :=
  ∀ t z : ℝ, 0 ≤ t → t^2 ≤ 2 → z = 1-t^2 →
    let m := val q.k + t * poly q.plus z
    0 ≤ m ∧ (q.weight z 1 ≤ 0 ∨ q.weight z 1 ^ 2 ≤ 16*q.tangent z*m^2)

def Lower : Prop :=
  ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
    let m := poly q.minus z
    0 ≤ m ∧ (q.weight z (-1) ≤ 0 ∨
      (1+z) * q.weight z (-1)^2 ≤ 8*val q.h*(1-z+val q.lo/2)*m^2)

theorem upper {w : ℕ} {s : List ℤ}
    (hc : Formula.cover w 92682 65536 q.plusF 0 s) : q.Upper := by
  intro t z ht ht' hz
  have h := Formula.cover_valid (z:=t) (by norm_num) (by norm_num; positivity)
    (by norm_num; nlinarith) hc
  simp only [plusF,Formula.valid,Expr.eval_sub,
    eval_write,Expr.eval,Int.cast_one,← hz] at h
  push_cast at h
  let m := val q.k + t * poly q.plus z
  have hm : (q.k:ℝ) + t * horner z q.plus = (unit:ℝ) * m := by
    unfold m
    rw [mul_add,val_mul,mul_left_comm (unit:ℝ) t,poly_mul]
  have hf : (unit:ℝ) * (4*z+1)^2 + 4*(q.b+q.cross:ℝ)*z + (q.c+q.d:ℝ) =
      unit * q.weight z 1 := by
    unfold weight val
    field_simp [unit_pos.ne']
    ring
  have ha : (2*(q.h:ℝ))*(1+z) + q.r = unit * q.tangent z := by
    rw [tangent,mul_add (unit:ℝ),mul_left_comm (unit:ℝ),val_mul,val_mul]
    ring
  rw [hm,hf,ha] at h
  refine ⟨nonneg_of_mul_nonneg_right h.1 unit_pos,?_⟩
  rcases h.2 with h|h
  · exact .inl (nonpos_of_mul_nonpos_right (neg_nonneg.mp h) unit_pos)
  right
  change q.weight z 1 ^ 2 ≤ 16 * q.tangent z * m^2
  apply le_of_mul_le_mul_left _ (pow_pos unit_pos 3)
  linarith

theorem lower {w : ℕ} {s : List ℤ}
    (hc : Formula.cover w 65537 65536 q.minusF (-65536) s) : q.Lower := by
  intro z hz hz'
  have h := Formula.cover_valid (z:=z) (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) hc
  simp only [minusF,Formula.valid,Expr.eval_sub,
    eval_write,Expr.eval] at h
  push_cast at h
  have hf : (unit:ℝ) * (4*z-1)^2 + 4*(q.b-q.cross:ℝ)*z + (q.d-q.c:ℝ) =
      unit * q.weight z (-1) := by
    unfold weight val
    field_simp [unit_pos.ne']
    ring
  have ha : (2*(unit:ℝ))*(1-z) + q.lo = (unit:ℝ) * (2 * (1-z+val q.lo/2)) := by
    unfold val
    field_simp [unit_pos.ne']
  rw [← poly_mul,hf,ha,← val_mul q.h] at h
  refine ⟨nonneg_of_mul_nonneg_right h.1 unit_pos,?_⟩
  rcases h.2 with h|h
  · exact .inl (nonpos_of_mul_nonpos_right (neg_nonneg.mp h) unit_pos)
  right
  apply le_of_mul_le_mul_left _ (pow_pos unit_pos 4)
  linarith

end Row
end Bilayer.Cert
