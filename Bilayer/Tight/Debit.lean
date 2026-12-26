module

public import Bilayer.Tight.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}

/-! # A polynomial upper bound -/

def debit (q₀ u A B : ℝ) (d : ℕ) :=
  let p := 3*q₀*u/4
  let s := 3*p+A
  let x := s-d*p
  let k := (4-d)*p+A
  let H := (B+x*s/3)/(2*q₀)
  let I := (B+k*k/3)/(2*q₀)
  (4-d)*(1/2+817/1000*x+
    ((1-portion u)*(289/500)+portion u/2+loadPair s x B/(6*q₀)+H+credit u)*s+H-credit u) +
    (1-portion u)*scatterBound d + loadPair k k B*traceBound d/(4*q₀) +
    d*(I-credit u+portion u/2)/2

theorem tight_le (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) :
    tight z u A B d ≤ debit (q z) u A B d + 4*credit u := by
  have he : 0 ≤ loadPair (room z u A d) (room z u A d) B := by
    have h : 0 ≤ 4-(d:ℝ) := by exact sub_nonneg.mpr (by exact_mod_cast hd)
    have hp := q_pos hz
    unfold room loadPair stake
    positivity
  obtain ⟨h₁,h₂⟩ := majorants hd
  have hs : closePrice z u A B d * Real.sqrt (d*((d:ℝ)+2)) ≤
      loadPair (room z u A d) (room z u A d) B*traceBound d/(4*q z) := by
    have h' := mul_le_mul_of_nonneg_left h₂ (div_nonneg he
      (by have := q_pos hz; positivity : 0 ≤ 4*q z))
    rw [show loadPair (room z u A d) (room z u A d) B*traceBound d/(4*q z) =
      loadPair (room z u A d) (room z u A d) B/(4*q z)*traceBound d by ring]
    refine le_trans (le_of_eq ?_) h'
    unfold closePrice q
    field_simp
  unfold tight
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (portion_le hu'))) hs) le_rfl) (le_of_eq ?_)
  dsimp only [debit,openPrice,reducedFree,samePrice,reducedMix,singleMax,dropPair,room]
  push_cast
  rw [show (4-((d:ℝ)+1))*stake z u+A = 3*stake z u+A-d*stake z u by ring]
  unfold stake
  ring

end Bilayer.Triplet.Cluster
