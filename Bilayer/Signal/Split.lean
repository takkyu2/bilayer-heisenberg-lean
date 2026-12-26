module

public import Bilayer.Signal.Band

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Bounds valid everywhere between the rational cuts -/

open Cert Cert.Expr

namespace Price

variable {p : Price} {q : Weights} {w : ℕ} {s : List ℤ} {t z : ℝ}

def Upper (p : Price) (q : Weights) : Prop :=
  0 < amplitude 1 1 q.b ∧
  ∀ z : ℝ, -1 ≤ z → z < 1 → Envelope (4-4*z) (p.charge z)
    (amplitude z 1 q.w) (p.rate z) (amplitude z 1 q.v) (amplitude z 1 q.b)

def Lower (p : Price) (q : Weights) : Prop :=
  ∀ z : ℝ, -1 ≤ z → z ≤ 1 → Envelope (4-4*z+2*p.ratio) (p.charge' z)
    (amplitude z (-1) q.w) (p.rate' z) (amplitude z (-1) q.v) (amplitude z (-1) q.b)

theorem upper_test (h : Formula.cover w 92682 65536 (p.plus q) 0 s)
    (ht : 0 ≤ t) (ht' : t^2 ≤ 2) (hz : z = 1-t^2) :
    0 < amplitude z 1 q.b ∧ 0 < p.kd + t*horner z p.d ∧
      safe (8*t^2*(p.kd + t*horner z p.d)) (t*amplitude z 1 q.w)
        (p.ka+t*horner z p.a) (t*amplitude z 1 q.v) (t*amplitude z 1 q.b) := by
  have he := Formula.cover_valid (z:=t) (by norm_num) (by norm_num; positivity)
    (by norm_num; nlinarith) h
  simp only [plus,Formula.valid,rule_ok,eval_atSign,eval_write,eval_sub,eval,Int.cast_one,
    ← hz] at he
  push_cast at he
  exact ⟨by linarith [he.1],by linarith [he.2.1],he.2.2⟩

theorem upper (h : Formula.cover w 92682 65536 (p.plus q) 0 s) : p.Upper q := by
  refine ⟨(upper_test (z:=1) (t:=0) h le_rfl (by norm_num) (by norm_num)).1,?_⟩
  intro z ha hb
  let t := √(1-z)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hh : t^2 = 1-z := Real.sq_sqrt (by linarith)
  obtain ⟨h₁,h₂,h₃⟩ := upper_test (z:=z) h ht.le (by linarith) (by linarith)
  have hs (k : ℤ) (f : List ℤ) :
      (k:ℝ)+t*horner z f = t*(horner z f + k*pole z) := by
    change _ = t*(horner z f + k*t⁻¹)
    field_simp
    ring
  rw [hs] at h₂
  rw [hs,hs] at h₃
  refine ⟨by linarith,pos_of_mul_pos_right h₂ ht.le,?_⟩
  intro x hx
  have hy := safe_ok h₃ (mul_pos ht h₁) (mul_nonneg (by positivity) h₂.le) hx
  rw [hh] at hy
  apply nonneg_of_mul_nonneg_right _ ht
  unfold charge rate
  linear_combination hy

theorem lower (h : Formula.cover w 65537 65536 (p.minus q) (-65536) s)
    (hr : 0 < p.ratio) : p.Lower q := by
  intro z ha hb
  have he := Formula.cover_valid (z:=z) (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) h
  simp only [minus,Formula.valid,rule_ok,eval_atSign,eval_write,eval_sub,eval] at he
  push_cast at he
  have h₁ : 0 < amplitude z (-1) q.b := by linarith [he.1]
  have h₂ : 0 < p.charge' z := by unfold charge'; linarith [he.2.1]
  have h₃ := he.2.2
  rw [show (8000*(1-z)+4*p.ref)*horner z p.altD =
    2*(4-4*z+2*p.ratio)*p.charge' z by unfold ratio charge'; ring] at h₃
  have h₀ : 0 < 4-4*z+2*p.ratio := by linarith
  exact ⟨h₀,h₂,fun _ hx => safe_ok h₃ h₁ (by positivity) hx⟩

end Price
end Bilayer.Signal
