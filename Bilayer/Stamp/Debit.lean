module

public import Bilayer.Adjacent.Debit
public import Bilayer.Marker.Slope

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths


def debit (Q u v A B : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  Adjacent.debit Q u v A B d - (4-(d:ℝ))*f d

variable {z u A B v : ℝ}

theorem tight_le (f : ℕ → ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A)
    (hb : 0 ≤ B) {d : ℕ} (hd : d ≤ 4) :
    cost z u v A B f d ≤ debit (q z) u v A B f d + 4*credit (raised u) := by
  unfold cost debit
  linarith only [Adjacent.tight_le hz hu hv ha hb hd]

end Bilayer.Triplet.Cluster.Marker
