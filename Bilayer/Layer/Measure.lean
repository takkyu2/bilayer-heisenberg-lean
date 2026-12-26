module

public import Bilayer.Remesh.Atoms
public import Bilayer.Pole.Pair
public import Bilayer.Pole.Cell
public import Bilayer.Resolution.Color

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

/-- Embed physical momentum into the two checkerboard coordinates. -/
def branch (q : Rung n) (b : Bool) : Mode n :=
  (if b then q + Resolution.corner n else q,b)

def reflected (I : Mode n → Rule) (p : Mode n) : Rule :=
  (2:ℝ)⁻¹ • (I p + I (mirrorX p))

def average (I : Mode n → Rule) (q : Rung n) : Law :=
  (2:ℝ)⁻¹ • (reflected I (branch q false) + reflected I (branch q true))

theorem reflected_apply (I : Mode n → Rule) (p : Mode n) (F : ℝ → ℝ) :
    reflected I p F = (I p F + I (mirrorX p) F) / 2 := by
  rw [reflected,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,div_eq_inv_mul]

theorem average_apply (I : Mode n → Rule) (q : Rung n) (F : ℝ → ℝ) :
    average I q F =
    (reflected I (branch q false) F + reflected I (branch q true) F) / 2 := by
  rw [average,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,div_eq_inv_mul]

theorem lap_branch (q : Rung n) (b : Bool) :
    lambda g (branch q b) = 4*(1-gamma q) + if b then 2*g else 0 := by
  cases b <;> simp [lambda,zeta,parityM,branch,sublatticeSign,Resolution.gamma_corner] <;> ring

theorem lap_mirror (p : Mode n) : lambda g (mirrorX p) = lambda g p := by
  simp [mirrorX,lambda,zeta,parityM,gamma]

theorem average_pos (hp : ∀ p F, (∀ x, 0 ≤ x → 0 ≤ F x) → 0 ≤ I p F)
    (q : Rung n) {F : ℝ → ℝ} (h : ∀ x, 0 ≤ x → 0 ≤ F x) :
    0 ≤ average I q F := by
  have ha (p : Mode n) : 0 ≤ reflected I p F := by
    rw [reflected_apply]
    exact div_nonneg (add_nonneg (hp _ _ h) (hp _ _ h)) (by norm_num)
  rw [average_apply]
  exact div_nonneg (add_nonneg (ha _) (ha _)) (by norm_num)

theorem average_inverse (hg : 0 ≤ g)
    (hi : ∀ p, 0 < lambda g p → ∀ A : ℝ, 0 ≤ A →
      ∀ F, (∀ x : ℝ, 0 < x → F x*x ≤ A) → I p F ≤ A/(2*lambda g p))
    (q : Rung n) (hq : q ≠ 0) (z : ℝ) :
    average I q (inverseAt z) ≤ 1/(8*(1-gamma q)) := by
  have hq' := gamma_lt hq
  have h (p : Mode n) (hl : 4*(1-gamma q) ≤ lambda g p) :
      I p (inverseAt z) ≤ 1/(8*(1-gamma q)) := by
    refine (hi p (by linarith) 1 zero_le_one _ ?_).trans
      (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
    intro x hx
    rw [inverseAt,ite_eq_right hx.ne',inv_mul_cancel₀ hx.ne']
  have hb (b : Bool) : reflected I (branch q b) (inverseAt z) ≤ 1/(8*(1-gamma q)) := by
    have hl : 4*(1-gamma q) ≤ lambda g (branch q b) := by
      rw [lap_branch]; split <;> linarith
    rw [reflected_apply]
    linarith only [h _ hl,h (mirrorX (branch q b)) (by rwa [lap_mirror])]
  rw [average_apply]
  linarith only [hb false,hb true]

end Bilayer.Layer
