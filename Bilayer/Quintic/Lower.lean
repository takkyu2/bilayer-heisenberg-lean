module

public import Bilayer.Quintic.Rates

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}

open Cert.Expr

variable {p : Price} {q : Weights} {e : ℤ} {m w : ℕ} {s r : List ℤ}


/-! # The branch with the additional rung energy -/

theorem test_lower (h : Formula.cover w 65537 65536 (lowerRule p q e) (-65536) s)
    {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    0 < p.charge' z ∧ 0 < eval z (criterion (right p q e)) := by
  have he := Formula.cover_valid (z:=z) (by norm_num) (by norm_num; linarith [hz.1])
    (by norm_num; linarith [hz.2]) h
  simp only [lowerRule,Formula.valid,eval_sub,eval_write,eval,Int.cast_one] at he
  unfold Price.charge'
  constructor <;> linarith [he.1,he.2]

theorem lower (he : 0 < e)
    (h : Formula.cover w 65537 65536 (lowerRule p q e) (-65536) s)
    (hb : Formula.cover m 65537 65536 (base (right p q e) 0) 0 r)
    (hr : 0 < p.ratio) : Lower p q e := by
  intro z ha hz
  have zi : z ∈ Set.Icc (-1:ℝ) 1 := ⟨ha,hz⟩
  refine ⟨by linarith,(test_lower h zi).1,?_⟩
  intro t ht
  have hh : 0 ≤ ((right p q e).atX z).atR t := by
    refine Quintic.lift isPreconnected_Icc ?_ hb ?_ zi ht
    · norm_num
    intro y hy
    obtain ⟨hc,hd⟩ := test_lower h hy
    rw [right_eq]
    exact ⟨mul_pos (by linarith [hy.2]) hc,by dsimp; positivity,hd⟩
  rw [right_eq] at hh
  exact hh

end Bilayer.Quintic
