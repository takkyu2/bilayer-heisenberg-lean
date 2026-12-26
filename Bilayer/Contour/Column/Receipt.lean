module

public import Bilayer.Contour.Column.Price
public import Bilayer.Stamp.Finish
public import Bilayer.Marker.Offer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Packets
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

variable {z u v t A B r : ℝ} {s : Weighted.Units} {V W : Plan} {C : BellVec n}
variable {e : ℕ} {b : Rates} {f : ℕ → ℝ}

theorem control (h : Represents s z t u V L K C i j)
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

theorem charged (h : Represents s z t u V L K C i j)
    (hn : 0 < n) (hd : Domain s z t) (hp : 0 < s.limit)
    (hl : L.Nodup) (hk : K.Nodup) (hdis : Disjoint L.toFinset K.toFinset)
    (hv : Verified s V L K m e b) (hb : Budget s b e z t u v A B r f) (hj : j ∈ links i) :
    Charged z u v A B r f C i j := by
  constructor
  · obtain ⟨α,_,_,_,he⟩ := h
    rw [← he]; exact read_iso hd.pos _ _ _
  intro M hm
  have ht := degree_le hn (insert j M) i
  rw [degree_insert hj hm] at ht
  exact (control h hd hp hl hk hdis hv hm).trans (hb.use (by omega : degree M i ≤ 3) j)

theorem redeem (hn : 0 < n) (hd : Domain s z t) (hp : 0 < s.limit)
    (hc : Invariant C) (ha : Charted n L K)
    (h₁ : Verified s V L K m e b) (h₂ : Verified s W K L m e b)
    (h₃ : Represents s z t u V L K C 0 (ex n))
    (h₄ : Represents s z t u W K L C (ex n) 0)
    (hb : Budget s b e z t u v A B r f) :
    CentreBound z u v A B r f C := by
  intro i j hj
  change Charged z u v A B r f C i j
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change Charged z u v A B r f C i (i-lattice n a)
    change i-lattice n a ∈ links i at hj
    have h := h₄.place hd.pos hc (i-lattice n a) a
    rw [place_zero,place_ex,sub_add_cancel] at h
    exact charged h hn hd hp ha.right ha.left ha.different.symm h₂ hb hj
  change Charged z u v A B r f C i (i+lattice n a)
  change i+lattice n a ∈ links i at hj
  have h := h₃.place hd.pos hc i a
  rw [place_zero,place_ex] at h
  exact charged h hn hd hp ha.left ha.right ha.different h₁ hb hj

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
end Bilayer.Triplet.Cluster.Stamp.Packets
