module

public import Bilayer.Ladder.Lower
public import XXZ.FilmGains

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}

variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}
  {q : U} {V : Bool → Col w → Bath.Mat d}


def gainAt (T : Bool → U → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) (z : Fin n)
    (P : Family n) (s : Bool) (g : ℝ) (a : Axis) : ℝ :=
  (∑ i : Span w, score T ρ s (dot (0 : Fin 1) (fromIx i) a * dot 0 (toIx i) a)) +
  weight g s * (∑ i : Fin w, score T ρ s (dot (0 : Fin 2) i a * dot 1 i a)) +
  (∑ i : Fin w, score T ρ s (dot (0 : Fin 3) i a * dot 2 i a)) +
  (∑ b, -score T ρ s (actual w z b a (familyK P s b a) (familyA P s b a)))

theorem gain_score (z : Fin n) (P : Family n) (s : Bool) (g : ℝ) :
    ∑ a, gainAt T ρ z P s g a =
      -score T ρ s (interior w isotropic) - score T ρ s (vertical w isotropic g s) -
        score T ρ s (across w isotropic) -
        score T ρ s (rim w z isotropic (familyK P) (familyA P) s) := by
  have hone (a) : isotropic a = 1 := by unfold isotropic coef; split <;> norm_num
  simp only [score,gainAt,Film.interior,vertical,neighbor,across,link,rim,unitCost,actual,
    Matrix.mul_smul,trace_sum,trace_neg,trace_smul,smul_eq_mul,Finset.mul_sum,mul_neg,
    sum_add_distrib,sum_neg_distrib,neg_neg,sub_eq_add_neg,hone,one_mul]
  congr 2
  all_goals first | exact sum_comm | (congr 1 <;> exact sum_comm)

theorem tally (z : Fin n) (P : Family n) (g : ℝ) :
    (∑ a, gainAt T ρ z P false g a) + (∑ a, gainAt T ρ z P true g a) =
      -2 * expense T ρ z isotropic (familyK P) (familyA P) g := by
  rw [gain_score,gain_score]
  unfold expense score average
  ring

end Bilayer.Ladder
