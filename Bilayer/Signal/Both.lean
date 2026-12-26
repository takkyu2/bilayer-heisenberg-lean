module

public import Bilayer.Signal.Flex

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


open Cert Cert.Expr
namespace Price
variable (p : Price)

def widePlus (q : Weights) : Formula :=
  let t := var
  let z := lit 1 - t.sq
  let A := lit p.ka + t*write z p.a
  let D := lit p.kd + t*write z p.d
  let b := atSign z 1 q.b
  .both (.nn (b-lit 1)) (.both (.nn (D-lit 1))
    (Relaxed.rule (lit 8*t.sq*D) (t*atSign z 1 q.w) A (t*atSign z 1 q.v) (t*b)))

def wideMinus (q : Weights) : Formula :=
  let z := var
  let A := write z p.altA
  let D := write z p.altD
  let b := atSign z (-1) q.b
  .both (.nn (b-lit 1)) (.both (.nn (D-lit 1))
    (Relaxed.rule ((lit 8000*(lit 1-z)+lit (4*p.ref))*D)
      (atSign z (-1) q.w) A (atSign z (-1) q.v) b))



variable {p : Price} {q : Weights} {w : ℕ} {s : List ℤ} {t z : ℝ}

theorem check_high (h : Formula.cover w 92682 65536 (p.widePlus q) 0 s)
    (ht : 0 ≤ t) (ht' : t^2 ≤ 2) (hz : z = 1-t^2) :
    0 < amplitude z 1 q.b ∧ 0 < p.kd + t*horner z p.d ∧
      Relaxed.safe (8*t^2*(p.kd + t*horner z p.d)) (t*amplitude z 1 q.w)
        (p.ka+t*horner z p.a) (t*amplitude z 1 q.v) (t*amplitude z 1 q.b) := by
  have he := Formula.cover_valid (z:=t) (by norm_num) (by norm_num; positivity)
    (by norm_num; nlinarith) h
  simp only [widePlus,Formula.valid,Relaxed.rule_ok,eval_atSign,eval_write,eval_sub,eval,Int.cast_one,
    ← hz] at he
  push_cast at he
  exact ⟨by linarith [he.1],by linarith [he.2.1],he.2.2⟩

theorem high (h : Formula.cover w 92682 65536 (p.widePlus q) 0 s) : p.Upper q := by
  refine ⟨(check_high (z:=1) (t:=0) h le_rfl (by norm_num) (by norm_num)).1,?_⟩
  intro z ha hb
  let t := √(1-z)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hh : t^2 = 1-z := Real.sq_sqrt (by linarith)
  obtain ⟨h₁,h₂,h₃⟩ := check_high (z:=z) h ht.le (by linarith) (by linarith)
  have hs (k : ℤ) (f : List ℤ) :
      (k:ℝ)+t*horner z f = t*(horner z f + k*pole z) := by
    change _ = t*(horner z f + k*t⁻¹)
    field_simp
    ring
  rw [hs] at h₂
  rw [hs,hs] at h₃
  refine ⟨by linarith,pos_of_mul_pos_right h₂ ht.le,?_⟩
  intro x hx
  have hy := Relaxed.safe_ok h₃ (mul_pos ht h₁) (mul_nonneg (by positivity) h₂.le) hx
  rw [hh] at hy
  apply nonneg_of_mul_nonneg_right _ ht
  unfold charge rate
  linear_combination hy

theorem low (h : Formula.cover w 65537 65536 (p.wideMinus q) (-65536) s)
    (hr : 0 < p.ratio) : p.Lower q := by
  intro z ha hb
  have he := Formula.cover_valid (z:=z) (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) h
  simp only [wideMinus,Formula.valid,Relaxed.rule_ok,eval_atSign,eval_write,eval_sub,eval] at he
  push_cast at he
  have h₁ : 0 < amplitude z (-1) q.b := by linarith [he.1]
  have h₂ : 0 < p.charge' z := by unfold charge'; linarith [he.2.1]
  have h₃ := he.2.2
  rw [show (8000*(1-z)+4*p.ref)*horner z p.altD =
    2*(4-4*z+2*p.ratio)*p.charge' z by unfold ratio charge'; ring] at h₃
  have h₀ : 0 < 4-4*z+2*p.ratio := by linarith
  exact ⟨h₀,h₂,fun _ hx => Relaxed.safe_ok h₃ h₁ (by positivity) hx⟩

end Price
end Bilayer.Signal
