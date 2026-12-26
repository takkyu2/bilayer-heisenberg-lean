module

public import Bilayer.Stamp.Redeem

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

variable {z u v t A B r : ℝ} {s : Weighted.Units} {V W : Plan} {C : BellVec n}
variable {e : ℕ} {b : Rates} {f : ℕ → ℝ}

open Slices

theorem coupon_bound {c : Chart} {T : Records} {F : ℕ → Rows}
    {w : List (ℕ × ℕ)} {k h : ℕ}
    (hn : 0 < n) (hd : Domain s z t) (hp : 0 < s.limit)
    (hc : Ready c T) (hlim : limited c) (hfit : c.Fits n)
    (hf : LocalMatch k F (kernelPlan h T)) (ha : Charted n L K)
    (h₁ : Verified s (forward w h k F T) L K m e b)
    (h₂ : Verified s (backward w h k F T) K L m e b)
    (hb : Budget s b e z t (rate w t) v A B r f) :
    CentreBound z (rate w t) v A B r f (centre n z t (Compact.expand (raw T))) := by
  obtain ⟨hp₁,hp₂⟩ := paid_channels hc hfit hd w h k F
  obtain ⟨he₁,he₂⟩ := both_channels hc hlim hfit hd.pos t w hf
  exact redeem hn hd hp (invariant_copies _) ha h₁ h₂
    ⟨_,ha.lo,ha.hi,hp₁,he₁⟩ ⟨_,ha.hi,ha.lo,hp₂,he₂⟩ hb
end Bilayer.Triplet.Cluster.Stamp
