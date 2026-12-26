module

public import Bilayer.Exchange.Rebate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Adjacent Spin Corner Paths

variable {R : ℝ} {f : ℕ → ℝ}

def excess (z u A : ℝ) (d : ℕ) :=
  reduction z (room z u A (d+1)) (singleMax z u A)

theorem rate_eq (z u A B : ℝ) (d : ℕ) :
    rate z u A B d = standard z u A B d - excess z u A d :=
  price_eq ..

def reward (z u A B R r b : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  f d + excess z u (A+(r-b)) d - excess z u A d +
    freeGain z u (A+R) B d + shift z u (A+(r-b)) b d -
    freeGain z u (A+(r-b)) (B+b) d

theorem award (hc : Compatible z u v A B C) (ho : CentreBound z u v A B R f C)
    (hy : Profile Y r b) (hS : singleMax z u A+(r-b) ≤ 1)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    : Grant z u v (A+(r-b)) (B+b) (reward z u A B R r b f) (C+Y) := by
  refine ⟨hc.terminal hy,?_⟩
  intro i j hj M hm T hi hT
  have he := increase hc.1.1 hy hn hz hz' hu hu' hS hj hm hi hT
  have ht := at_centre ho hz hj hm hi hT
  dsimp only at ht ⊢
  rw [rate_eq,rate_eq] at he
  unfold reward
  have h := total_add (remnant z u i j (trimmed M i j (C+Y)) T -
    remnant z u i j (trimmed M i j C) T) (remnant z u i j (trimmed M i j C) T)
  rw [sub_add_cancel] at h
  linarith only [he,ht,h]


end Bilayer.Triplet.Cluster.Marker.Exchange
