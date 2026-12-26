module

public import XXZ.BandsClosing

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

/-- A strictly positive reference distribution on three nonzero frequencies.
Its first, third, and fifth moments can be adjusted independently. -/
def weight₁ (a b c : ℝ) := 1/100 + (c-13*b+36*a)/24
def weight₂ (a b c : ℝ) := 1/100 - (c-10*b+9*a)/30
def weight₃ (a b c : ℝ) := 1/100 + (c-5*b+4*a)/120

def three (a b c : ℝ) : Law where
  toFun f := weight₁ a b c * f 1 + weight₂ a b c * f 2 + weight₃ a b c * f 3
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem three_apply (a b c : ℝ) (f : ℝ → ℝ) :
    three a b c f = weight₁ a b c * f 1 + weight₂ a b c * f 2 + weight₃ a b c * f 3 := rfl

theorem moments_three (a b c : ℝ) :
    three a b c (fun z => z^1) = 6/100 + a ∧
    three a b c (fun z => z^3) = 36/100 + b ∧
    three a b c (fun z => z^5) = 276/100 + c := by
  simp only [three_apply,weight₁,weight₂,weight₃]
  exact ⟨by ring, by ring, by ring⟩

theorem valid_three {a b c : ℝ} (ha : |a| ≤ 1/1000) (hb : |b| ≤ 1/1000)
    (hc : |c| ≤ 1/1000) :
    Controls (three a b c) ∧ Capped (three a b c) (1/32) ∧ three a b c 1 ≤ 1 := by
  rw [abs_le] at ha hb hc
  have h₁ : 0 ≤ weight₁ a b c := by unfold weight₁; linarith
  have h₂ : 0 ≤ weight₂ a b c := by unfold weight₂; linarith
  have h₃ : 0 ≤ weight₃ a b c := by unfold weight₃; linarith
  obtain ⟨e,f,t⟩ := moments_three a b c
  have hw : Controls (three a b c) := by
    refine ⟨⟨by linarith,by linarith,by linarith⟩,?_⟩
    intro F h
    rw [three_apply]
    exact add_nonneg (add_nonneg (mul_nonneg h₁ (h 1 (by norm_num)))
      (mul_nonneg h₂ (h 2 (by norm_num)))) (mul_nonneg h₃ (h 3 (by norm_num)))
  refine ⟨hw,⟨fun h => hw.mono h,?_⟩,?_⟩
  · intro r
    norm_num [three_apply,inverseAt,weight₁,weight₂,weight₃]
    linarith
  · simp only [three_apply,Pi.one_apply,weight₁,weight₂,weight₃]
    linarith

end Bilayer.Remesh
