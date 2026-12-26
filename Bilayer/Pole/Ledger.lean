module

public import Bilayer.Pole.Local
public import Bilayer.Pole.Peak

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


def prices (a b : Coefficients) (c : ℤ) (d e : Mode n → ℝ)
    (p : Mode n) : Fin 5 → ℝ :=
  ![onGrid (planeTest a) p, d p, onGrid (planeTest b) p, e p, (c : ℝ)]

def fixedRows (a b : Coefficients) (c : ℤ) : Lin :=
  rows 0 a ++ rows 2 b ++ Lin.mul c Fourth.fourthRow

def localPrice (u : Wave (box n g)) (a b : Coefficients) (c : ℤ) (d e : Mode n → ℝ) :=
  Lin.val u (fixedRows a b c)
  - 8 * ((𝔼 p, d p * (4+4*zeta p))*obs u 27 + (𝔼 p, d p * (1+parityM p))*g*obs u 3)
  + ∑ x ∈ reachSet 3, projection e x * Lin.val u (Lin.localLin 3 x)

/-- No restriction on the distances of the equal-time probes or on the
size of the first-moment multiplier. -/
theorem localPrice_eq (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (a b : Coefficients) (c : ℤ) (d e : Mode n → ℝ)
    (hb : ∀ z ∈ b, Close 4 z.1) (he : ∀ p, e (mirrorX p) = e p) :
    localPrice u a b c d e = 96 * 𝔼 p, ∑ k, prices a b c d e p k * spectrum u p k.val := by
  have ha : ∀ z ∈ a, Accepts 0 z.1 := fun _ _ => .inl rfl
  have hf : ∀ z ∈ b, Accepts 2 z.1 := fun z hz => .inr ⟨.inl rfl,hb z hz⟩
  simp only [localPrice,fixedRows,Lin.val_append,Lin.val_mul,
    rows_val hn hg hu ha,rows_val hn hg hu hf,Fourth.row_four hn hg hu,
    Fin.sum_univ_five,prices,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.val_zero,Fin.val_one,expect_add_distrib]
  norm_num
  rw [← mul_expect]
  linarith only [project_one hn hg hu d,project_three hn hg hu e he]

end Bilayer.Pole
