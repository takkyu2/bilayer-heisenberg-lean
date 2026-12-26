module

public import Bilayer.Cluster.Confinement

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # A cubic polynomial upper bound for the local rates -/

def scatterBound : ℕ → ℝ
  | 0 => 0
  | 1 => 1/2
  | 2 => 866026/1000000
  | 3 => 1224745/1000000
  | _ => 1581139/1000000

def traceBound : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1632994/1000000
  | 3 => 2236068/1000000
  | _ => 2828428/1000000

theorem majorants {d : ℕ} (hd : d ≤ 4) :
    Real.sqrt (d * (2*(d:ℝ)+2))/4 ≤ scatterBound d ∧
    Real.sqrt (d*((d:ℝ)+2))/Real.sqrt 3 ≤ traceBound d := by
  constructor
  · rw [div_le_iff₀ (by norm_num),Real.sqrt_le_iff]
    interval_cases d <;> norm_num [scatterBound]
  rw [← Real.sqrt_div (by positivity),Real.sqrt_le_iff]
  interval_cases d <;> norm_num [traceBound]

def charge (q₀ u A B : ℝ) (d : ℕ) :=
  let p := 3*q₀*u/4
  let s := 3*p+A
  let x := s-d*p
  let k := (4-d)*p+A
  let H := (B+s*s/3)/(2*q₀)
  (4-d)*(1/2+817/1000*x+
    (289/500+loadPair s x (p+B)/(6*q₀)+H+credit u)*s+H-credit u) +
    scatterBound d + loadPair k k (p+B)*traceBound d/(4*q₀) +
    d*(H-credit u)/2

theorem price_le (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) :
    price z u A B d ≤ charge (q z) u A B d + 4*credit u := by
  have he : 0 ≤ loadPair (room z u A d) (room z u A d) (fullMax z u B) := by
    have h : 0 ≤ 4-(d:ℝ) := by exact sub_nonneg.mpr (by exact_mod_cast hd)
    have hp := q_pos hz
    unfold room fullMax loadPair stake
    positivity
  obtain ⟨h₁,h₂⟩ := majorants hd
  have hs : tracePrice z u A B d * Real.sqrt (d*((d:ℝ)+2)) ≤
      loadPair (room z u A d) (room z u A d) (fullMax z u B)*traceBound d/(4*q z) := by
    have h' := mul_le_mul_of_nonneg_left h₂ (div_nonneg he
      (by have := q_pos hz; positivity : 0 ≤ 4*q z))
    rw [show loadPair (room z u A d) (room z u A d) (fullMax z u B)*traceBound d/(4*q z) =
      loadPair (room z u A d) (room z u A d) (fullMax z u B)/(4*q z)*traceBound d by ring]
    refine le_trans (le_of_eq ?_) h'
    unfold tracePrice q
    field_simp
  unfold price
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl h₁) hs) le_rfl) (le_of_eq ?_)
  dsimp only [charge,freePrice,free,balanceMax,localPrice,mixCost,singleMax,dropPair,fullMax,room]
  push_cast
  rw [show (4-((d:ℝ)+1))*stake z u+A = 3*stake z u+A-d*stake z u by ring]
  unfold stake
  ring

end Bilayer.Triplet.Cluster
