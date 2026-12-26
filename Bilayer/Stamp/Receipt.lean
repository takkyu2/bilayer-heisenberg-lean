module

public import Bilayer.Stamp.Placed
public import Bilayer.Marker.Offer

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

theorem allowance_mono (b : Rates) {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') :
    allowance b x' y' ≤ allowance b x y := by
  have hx' := cash_nonneg b.first
  have hy' := cash_nonneg b.second
  unfold allowance
  gcongr

theorem Represents.control (h : Represents s z t u V L K C i j)
    (hd : Domain s z t) (hp : 0 < s.limit)
    (hl : L.Nodup) (hk : K.Nodup) (hdis : Disjoint L.toFinset K.toFinset)
    (hv : Verified s V L K m e b) (hm : j ∉ M) :
    total (prune (discard M i j) (Marker.invoice z u i j C)) ≤
      t/s.limit * allowance b (degree M i) (Corner.outside M i j ∩ M).card + cash e := by
  obtain ⟨α,h₁,h₂,h₃,h₄⟩ := h
  let P := occupied α L (discard M i j)
  let Q := occupied α K (discard M i j)
  have hP : P ⊆ L.toFinset := filter_subset _ _
  have hQ : Q ⊆ K.toFinset := filter_subset _ _
  rw [← h₄]
  apply (hv.control hd hp hl hk (fun a ha => List.mem_toFinset.mp (hP ha))
    (fun a ha => List.mem_toFinset.mp (hQ ha)) (hdis.mono hP hQ) ?_ h₃).trans
  · exact add_le_add (mul_le_mul_of_nonneg_left
      (allowance_mono b (h₁.size hm) (h₂.more M)) (div_nonneg hd.nonneg hp.le)) le_rfl
  intro a ha
  rcases mem_union.mp ha with h|h <;> exact (mem_filter.mp h).2

def Budget (s : Weighted.Units) (b : Rates) (e : ℕ) (z t u v A B r : ℝ) (f : ℕ → ℝ) : Prop :=
  6*q z * (3*u/32) ≤ t/s.limit * cash b.second ∧
  ∀ d : ℕ, d ≤ 3 →
    t/s.limit * (cash b.ceiling - d*cash b.first) + cash e ≤
      6*q z * (standard z u A B d - Adjacent.freeGain z u (A+r) B d -
        Paths.busyCount d * (3*v/32) - f d)

theorem Budget.use (hb : Budget s b e z t u v A B r f) (hd : degree M i ≤ 3) (j : Rung n) :
    t/s.limit * allowance b (degree M i) (Corner.outside M i j ∩ M).card + cash e ≤
    6*q z * (standard z u A B (degree M i) - Adjacent.freeGain z u (A+r) B (degree M i)
      - tax u v M i j - f (degree M i)) := by
  have hx := mul_le_mul_of_nonneg_left hb.1
    (Nat.cast_nonneg (α:=ℝ) (Corner.outside M i j ∩ M).card)
  unfold allowance tax
  linarith only [hx,hb.2 _ hd]
end Bilayer.Triplet.Cluster.Stamp
