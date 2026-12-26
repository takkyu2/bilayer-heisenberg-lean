module

public import Bilayer.Stamp.Receipt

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

def Charged (z u v A B R : ℝ) (f : ℕ → ℝ) (C : BellVec n) (i j : Rung n) : Prop :=
  Isotropic (Marker.invoice z u i j C) ∧
    ∀ M : Finset (Rung n), j ∉ M →
      let d := degree M i
      total (prune (discard M i j) (Marker.invoice z u i j C)) ≤
        6*q z * (standard z u A B d - Adjacent.freeGain z u (A+R) B d - tax u v M i j - f d)

theorem Represents.charged (h : Represents s z t u V L K C i j)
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
  exact (h.control hd hp hl hk hdis hv hm).trans (hb.use (by omega : degree M i ≤ 3) j)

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
    exact h.charged hn hd hp ha.right ha.left ha.different.symm h₂ hb hj
  change Charged z u v A B r f C i (i+lattice n a)
  change i+lattice n a ∈ links i at hj
  have h := h₃.place hd.pos hc i a
  rw [place_zero,place_ex] at h
  exact h.charged hn hd hp ha.left ha.right ha.different h₁ hb hj
end Bilayer.Triplet.Cluster.Stamp
