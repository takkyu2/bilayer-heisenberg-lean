module

public import Bilayer.Pole.Sine
public import Bilayer.Pole.Peak

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

def responseWave (odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) (i : ι) (y : ℝ) :=
  f i * parallel odd (r i).2 y

def surface (odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) (x y : ℝ) :=
  ∑ i, ∑ j, f i * f j * harmonic x ((r i).1+(r j).1+1) *
    pairWave odd (r i).2 (r j).2 y

def face (s odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :=
  if p.2 = s then surface odd r f (stratum s p.1.1) (stratum s p.1.2) else 0

theorem face_eq (s odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    face s odd r f p =
      sectionWeight s (fun i => (r i).1) (responseWave odd r f) p := by
  unfold face sectionWeight
  split
  · unfold sectionGram surface
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← product_to_sum _ _ _ (stratum_bound _ _)]
    unfold responseWave
    ring
  rfl

def encode (n : ℕ) (s odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) : Beam :=
  let e := (Fintype.equivFin (ι × Coord n)).symm
  ⟨_,s,fun i => sections (fun j => (r j).1) (e i),
    fun i => transverseCoeff s (responseWave odd r f) (e i)⟩

theorem encode_fits {r : ι → CellIndex} (s odd : Bool) (f : ι → ℝ)
    (h : ∀ i, k ≤ (r i).1 ∧ (r i).1+k ≤ n) :
    (encode n s odd r f).fits n k :=
  fun i => h (((Fintype.equivFin (ι × Coord n)).symm i).1)

theorem encode_weight (s odd : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    (encode n s odd r f).weight p = face s odd r f p := by
  rw [face_eq,section_weight]
  unfold Beam.weight branch
  by_cases hp : p.2 = s
  · simp only [encode,hp,↓reduceIte,quadratic]
    let e := (Fintype.equivFin (ι × Coord n)).symm
    refine Fintype.sum_equiv e _ _ ?_
    intro i
    refine Fintype.sum_equiv e _ _ ?_
    intro j
    rfl
  simp only [encode,hp,↓reduceIte]

theorem face_even (hg : 0 ≤ g) (hu : Ground (box n g) u) (s odd : Bool)
    {r : ι → CellIndex} (f : ι → ℝ)
    (h : ∀ i, k ≤ (r i).1 ∧ (r i).1+k ≤ n) :
    0 ≤ (-1:ℝ)^k * ∑ p, face s odd r f p * spectrum u p (k+k) := by
  simp_rw [face_eq]
  exact section_even hg hu s _ h

theorem face_pole (hg : 0 ≤ g) (hu : Ground (box n g) u) (s odd : Bool)
    {r : ι → CellIndex} (f : ι → ℝ)
    (h : ∀ i, (r i).1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∑ p, face s odd r f p * resolvent u p t := by
  simp_rw [face_eq]
  exact section_pole hg hu s _ h ht

end Bilayer.Pole
