module

public import Bilayer.Interior.Side.Fenced
public import Bilayer.Stamp.Debit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-- Reduction for simultaneous contractions. -/
def rootLower (d : ℕ) := if d = 1 then (1:ℝ) else Adjacent.lower d

theorem sqrt_ge {d : ℕ} (hd : d ≤ 4) :
    rootLower d * Real.sqrt 3 ≤ Real.sqrt ((d:ℝ)*(d+2)) := by
  by_cases he : d = 1
  · norm_num [he,rootLower]
  simpa [rootLower,he] using Adjacent.lower_le hd

def cutMove : ℕ → ℝ
  | 1 => 1/16
  | 3 => 16925/100000
  | 4 => -26517/100000
  | _ => 0

theorem cut_le (hu : 0 ≤ u) {d : ℕ} (hd : d ≤ 4) :
    cutMove d * u ≤ (adjust u d - rebate u d) * Real.sqrt ((d:ℝ)*(d+2)) - correction u d := by
  have h₃ : (6708:ℝ)/1000 ≤ Real.sqrt 3 * Real.sqrt 15 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have h₄ : Real.sqrt 3 * Real.sqrt 24 ≤ (848544:ℝ)/100000 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have h₁ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  interval_cases d <;>
    norm_num [cutMove,adjust,available,received,extra,rebate,unitCost,correction,max_def] <;>
    linarith only [mul_le_mul_of_nonneg_right h₃ hu,mul_le_mul_of_nonneg_right h₄ hu,
      congrArg (· * u) h₁,hu]

def discount (Q u A : ℝ) (d : ℕ) :=
  39/100 * rootLower d * ((4-d:ℝ)*(3*Q*u/4)+A)^2/(4*Q)

theorem discount_le (hz : 0 < z) {d : ℕ} (hd : d ≤ 4) :
    discount (q z) u A d ≤ (traceCap z u A B d - boundary z u A B d) *
      Real.sqrt ((d:ℝ)*(d+2)) := by
  have h := mul_le_mul_of_nonneg_left (sqrt_ge hd) (sq_nonneg (room z u A d))
  unfold discount traceCap boundary closePrice loadPair press
  unfold room stake q at h ⊢
  field_simp at h ⊢
  linarith only [h]

def estimate (Q u v A B : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  Marker.debit Q u v A B f d - discount Q u A d - cutMove d * u

theorem upper (f : ℕ → ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A)
    (hb : 0 ≤ B) {d : ℕ} (hd : d ≤ 4) :
    net z u v A B f d ≤ estimate (q z) u v A B f d + 4*credit (raised u) := by
  have hc := Marker.tight_le f hz hu hv ha hb hd
  unfold Marker.cost Adjacent.cost at hc
  unfold net gross expense Side.estimate
  linarith only [hc,cut_le hu hd,discount_le (u:=u) (A:=A) (B:=B) hz hd]

end Bilayer.Triplet.Cluster.Interior.Side
