module

public import Bilayer.Corner.Geometry
public import Bilayer.Corner.Close

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # New charges on directed edges -/

def inside (M : Finset (Rung n)) (i j : Rung n) := targets i j (links i \ M)
def outside (M : Finset (Rung n)) (i j : Rung n) := targets i j (links i ∩ M)

def shiftIn (z u : ℝ) (i j : Rung n) (T M : Finset (Rung n)) (Y : BellVec n) :=
  innerPart z i j (reserve z u j (T \ M)) Y

def shiftOut (z u : ℝ) (i j : Rung n) (T M : Finset (Rung n)) (Y : BellVec n) :=
  outerPart z i j (reserve z u j (T \ M)) Y

def feeIn (u : ℝ) (i j : Rung n) (T M : Finset (Rung n)) (Y : BellVec n) :=
  ((T \ M).card:ℝ) * (Real.sqrt 3*u/8) * total (tracePair i j Y)

def feeOut (u : ℝ) (T M : Finset (Rung n)) (Y : BellVec n) :=
  (((T \ M).card:ℝ)*u/8 + (T ∩ M).card*(7*u/32)) * total Y

def move (z u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then shiftIn z u i j (inside M i j) M Y
    else shiftOut z u i j (outside M i j) M Y
  else 0

def fee (u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then feeIn u i j (inside M i j) M Y
    else feeOut u (outside M i j) M Y
  else 0

theorem balance_free (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) (M : Finset (Rung n)) :
    let T := outside M i j
    let x := single j i (trimmed M i j C)
    total x ≤ singleMax z u A - (T ∩ M).card*stake z u ∧
    total (x + reserve z u j (T \ M)) ≤
      singleMax z u A - (((T \ M).card:ℝ)+(T ∩ M).card)*stake z u := by
  let T := outside M i j
  have ht : (T ∩ M).card + (1:ℝ) ≤ degree (insert i M) j :=
    blocked M (link_symm hj) inter_subset_left
  have h₀ := hc.trimmed_single hn hz hu M (link_symm hj)
  have h₁ := trimmed_reserve hc hn hz hu (link_symm hj)
    (spare j M (inter_subset_left (s₁:=links i) (s₂:=M)))
  have hh := mul_le_mul_of_nonneg_right ht (stake_nonneg hz hu)
  rw [trimmed_swap] at h₀ h₁
  dsimp only
  unfold singleMax outside
  dsimp only [T,outside] at hh
  unfold room at h₀ h₁
  constructor
  · linarith only [h₀,hh]
  linarith only [h₁,hh]

end Bilayer.Triplet.Cluster.Corner
