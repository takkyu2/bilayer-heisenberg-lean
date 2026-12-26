module

public import Bilayer.Marker.Rise
public import Bilayer.Marker.Toll
public import Bilayer.Adjacent.Closed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Adjacent Spin Corner Paths

variable {R : ℝ} {f : ℕ → ℝ}

/-! # A certificate at the centre and its price at the endpoint -/

def CentreBound (z u v A B R : ℝ) (f : ℕ → ℝ) (C : BellVec n) : Prop :=
  ∀ i, ∀ j ∈ links i, Isotropic (invoice z u i j C) ∧
    ∀ M : Finset (Rung n), j ∉ M →
      let d := degree M i
      total (prune (((M.erase i).erase j).image some) (invoice z u i j C)) ≤
        6*q z * (standard z u A B d - freeGain z u (A+R) B d - tax u v M i j - f d)

def Grant (z u v A B : ℝ) (f : ℕ → ℝ) (C : BellVec n) : Prop :=
  Compatible z u v A B C ∧
  ∀ i, ∀ j ∈ links i, ∀ M : Finset (Rung n), j ∉ M →
    ∀ T : BellVec n, Filled i T → Clear j T →
      let d := degree M i
      total (remnant z u i j (trimmed M i j C) T) ≤
        (standard z u A B d - freeGain z u A B d - tax u v M i j - f d) * total T

theorem at_centre (ho : CentreBound z u v A B R f C) (hz : 0 < z)
    (hj : j ∈ links i) (hm : j ∉ M) (hi : Filled i T) (hT : Clear j T) :
    let d := degree M i
    total (remnant z u i j (trimmed M i j C) T) ≤
      (standard z u A B d - freeGain z u (A+R) B d - tax u v M i j - f d) * total T := by
  exact invoice_bound hz (link_ne hj) hi hT (by simp) (by simp) (ho i j hj).1 ((ho i j hj).2 M hm)

theorem freed (z u A B r b R : ℝ) (d : ℕ) (hz : 0 < z) (hb : 0 ≤ b) (hr : r ≤ R)
    (hB : 0 ≤ B) :
    freeGain z u (A+(r-b)) (B+b) d ≤
      freeGain z u (A+R) B d + freeGain z u (A+(r-b)) b d := by
  simp only [freeGain]
  split
  · simp
  rw [mul_add]
  have hq := q_pos hz
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hB) le_rfl
  unfold Adjacent.saving singleMax
  gcongr
  linarith

theorem award (hc : Compatible z u v A B C) (ho : CentreBound z u v A B R f C)
    (hy : Profile Y r b) (hr : r ≤ R)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hB : 0 ≤ B) : Grant z u v (A+(r-b)) (B+b) f (C+Y) := by
  refine ⟨hc.terminal hy,?_⟩
  intro i j hj M hm T hi hT
  have he := increase hc.1.1 hy hn hz hz' hu hu' hj hm hi hT
  have ht := at_centre ho hz hj hm hi hT
  dsimp only at ht ⊢
  have hn₀ := mul_le_mul_of_nonneg_right
    (freed z u A B r b R (degree M i) hz hy.range.1 hr hB) (total_nonneg T)
  have h := total_add (remnant z u i j (trimmed M i j (C+Y)) T -
    remnant z u i j (trimmed M i j C) T) (remnant z u i j (trimmed M i j C) T)
  rw [sub_add_cancel] at h
  linarith only [he,ht,h,hn₀]

end Bilayer.Triplet.Cluster.Marker
