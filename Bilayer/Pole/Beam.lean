module

public import Bilayer.Pole.Stencil

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {m : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

/-- A real factor of a spatial Gram matrix, without a rank constraint. -/
structure Beam where
  size : ℕ
  parity : Bool
  cells : Fin size → CellIndex
  coeff : Fin size → ℝ

def Beam.fits (n k : ℕ) (B : Beam) : Prop :=
  ∀ i, k ≤ (B.cells i).1 ∧ (B.cells i).1+k ≤ n

def Beam.weight (B : Beam) (p : Mode n) := branch B.parity B.cells B.coeff p

def correction (D : ℕ) (B : List Beam) (p : Mode n) :=
  (-1:ℝ)^(D/2) * (B.map fun q => q.weight p).sum

def allowed (n D : ℕ) (B : List Beam) :=
  ∀ q ∈ B, D = D/2 + D/2 ∧ q.fits n (D/2)

theorem corrects (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {D : ℕ} {B : List Beam} (hB : allowed n D B) :
    0 ≤ ∑ p, correction D B p * spectrum u p D := by
  induction B with
  | nil => simp [correction]
  | cons q tail ih =>
    obtain ⟨hd,h⟩ := hB q (by simp)
    have ht := ih (fun b hb => hB b (List.mem_cons_of_mem q hb))
    have hx := gram_even hg hu q.parity q.coeff h
    rw [← hd] at hx
    simp only [correction,List.map_cons,List.sum_cons,mul_add,add_mul,sum_add_distrib]
    simp only [mul_sum,← mul_assoc] at hx
    exact add_nonneg hx ht

theorem ray_corrects (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {t : ℝ} (ht : 0 < t) {q : Beam} (h : q.fits n 0) :
    0 ≤ ∑ p, q.weight p * resolvent u p t := by
  exact gram_pole hg hu q.parity q.coeff (fun i => (h i).2) ht

def payment (w : Mode n → Fin m → ℝ) (B : Fin m → List Beam)
    (q : ι → Beam) (ν : ι → ℝ) (p : Mode n) :=
  stencil (fun k => w p k + correction k.val (B k) p) ν (fun i => (q i).weight p)

def reported (u : Wave (box n g)) (w : Mode n → Fin m → ℝ) :=
  ∑ p, ∑ k, w p k * spectrum u p k.val

theorem cancellation (hg : 0 ≤ g) (hu : Ground (box n g) u) (w : Mode n → Fin m → ℝ)
    {B : Fin m → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i) :
    reported u w ≤ ∑ p,
      observed u p (fun k => w p k + correction k.val (B k) p) ν (fun i => (q i).weight p) := by
  simp only [reported,observed,add_mul,sum_add_distrib]
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  · rw [sum_comm]
    exact sum_nonneg fun k _ => corrects hg hu (hB k)
  · rw [sum_comm]
    exact sum_nonneg fun i _ => ray_corrects hg hu (hν i) (hq i)

end Bilayer.Pole
