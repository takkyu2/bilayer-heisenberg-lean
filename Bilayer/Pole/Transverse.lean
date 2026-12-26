module

public import Bilayer.Pole.Select

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {ι : Type} [Fintype ι] {k : ℕ}
set_option maxHeartbeats 500000

def sectionGram (r : ι → ℕ) (f : ι → ℝ → ℝ) (x y : ℝ) :=
  ∑ i, ∑ j, f i y * f j y * harmonic x (r i + r j + 1)

def sectionWeight (s : Bool) (r : ι → ℕ) (f : ι → ℝ → ℝ) (p : Mode n) :=
  if p.2 = s then sectionGram r f (stratum s p.1.1) (stratum s p.1.2)
  else 0

def sections (r : ι → ℕ) (i : ι × Coord n) : CellIndex := (r i.1,i.2.val)
def transverseCoeff (s : Bool) (f : ι → ℝ → ℝ) (i : ι × Coord n) :=
  cosineCoeff s (f i.1) i.2

theorem section_quadratic (s : Bool) (r : ι → ℕ) (f : ι → ℝ → ℝ)
    (x : ℝ) (q : Coord n) :
    quadratic (sections (n:=n) r) (transverseCoeff s f) x (stratum s q) =
      sectionGram r f x (stratum s q) := by
  simp only [quadratic,Fintype.sum_prod_type,sectionGram]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← select_cosine s (f i) q,← select_cosine s (f j) q]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [transverseCoeff,sections,gram]
  ring

theorem section_weight (s : Bool) (r : ι → ℕ) (f : ι → ℝ → ℝ) (p : Mode n) :
    sectionWeight s r f p =
      branch s (sections (n:=n) r) (transverseCoeff s f) p := by
  unfold sectionWeight branch
  split
  · subst s
    exact (section_quadratic p.2 r f _ p.1.2).symm
  rfl

theorem section_even (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (s : Bool) {r : ι → ℕ} (f : ι → ℝ → ℝ)
    (h : ∀ i, k ≤ r i ∧ r i+k ≤ n) :
    0 ≤ (-1:ℝ)^k * ∑ p, sectionWeight s r f p * spectrum u p (k+k) := by
  simp_rw [section_weight]
  exact gram_even hg hu s _ fun i => h i.1

theorem section_pole (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (s : Bool) {r : ι → ℕ} (f : ι → ℝ → ℝ)
    (h : ∀ i, r i ≤ n) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∑ p, sectionWeight s r f p * resolvent u p t := by
  simp_rw [section_weight]
  exact gram_pole hg hu s _ (fun i => h i.1) ht

end Bilayer.Pole
