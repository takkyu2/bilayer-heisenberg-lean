module

public import Bilayer.Below.Contact.Both
public import Bilayer.Contour.Column.Receipt

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

/-! Retain the translation used to realize each marked column.
When the source vertex has positive degree there is at least one
other occupied neighbour, so the reduced tail estimate applies. -/

section
variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R} {D : Finset R} {B H : Finset ℕ} {L K : List ℕ}
  {v : Rates} {e : ℕ}

theorem estimate {e' : ℕ} (hv : Packets.Verified s V L K m e v)
    (h : Domain s z t) (hpos : 0 < s.limit)
    (hL : L.Nodup) (hK : K.Nodup)
    (hb : ∀ k ∈ B, k ∈ L) (hh : ∀ k ∈ H, k ∈ K) (hd : Disjoint B H)
    (hB : ∀ k ∈ B ∪ H, α (pt k) ∈ D) (ht : total (prune D (readAt α z t (later m V))) ≤ cash e') :
    total (prune D (readAt α z t V)) ≤ (t/s.limit)*allowance v B.card H.card + cash e' := by
  have h0 (r : ℝ) : prune D (atMost α z r V 0) = 0 := by
    rw [atMost_zero,← amountAt_gathered,hv.2.1,show amountAt α z [] = 0 by rfl,map_zero]
  have hh' := hv.priced h hL hK hb hh hd hB
  have hi := abel_bound (F:=fun j => prune D (atMost α z (t/s.limit*s.limit) V j))
    (G:=fun j => prune D (atMost α z s.limit V j))
    (div_nonneg h.nonneg hpos.le) ((div_le_one hpos).mpr h.le)
    (h0 (t/s.limit*s.limit)) (h0 s.limit) (clipped_step α z s.limit (t/s.limit) V D) hv.1 hh'
  rw [div_mul_cancel₀ _ hpos.ne'] at hi
  have he : readAt α z t V = atMost α z t V m + readAt α z t (later m V) := by
    rw [atMost,sub_add_cancel]
  rw [he,map_add]
  exact (total_add _ _).trans (add_le_add hi ht)

end

open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

variable {z u v t A B r : ℝ} {s : Weighted.Units} {V W : Plan} {C : BellVec n}
variable {e e' : ℕ} {b : Rates} {f : ℕ → ℝ}

def Funding (s : Weighted.Units) (b : Rates) (e e' : ℕ) (z t u v A B r : ℝ) (f : ℕ → ℝ) : Prop :=
  6*q z * (3*u/32) ≤ t/s.limit * cash b.second ∧
  ∀ d : ℕ, d ≤ 3 →
    t/s.limit * (cash b.ceiling - d*cash b.first) + cash (if d = 0 then e else e') ≤
      6*q z * (standard z u A B d - Adjacent.freeGain z u (A+r) B d -
        Paths.busyCount d * (3*v/32) - f d)

theorem Funding.use (hb : Funding s b e e' z t u v A B r f) (hd : degree M i ≤ 3) (j : Rung n) :
    t/s.limit * allowance b (degree M i) (Corner.outside M i j ∩ M).card + cash (if degree M i = 0 then e else e') ≤
    6*q z * (standard z u A B (degree M i) - Adjacent.freeGain z u (A+r) B (degree M i)
      - tax u v M i j - f (degree M i)) := by
  have hx := mul_le_mul_of_nonneg_left hb.1
    (Nat.cast_nonneg (α:=ℝ) (Corner.outside M i j ∩ M).card)
  unfold allowance tax
  linarith only [hx,hb.2 _ hd]

def Placed (s : Weighted.Units) (z t u : ℝ) (V : Plan) (L K : List ℕ)
    (C : BellVec n) (i j : Rung n) : Prop :=
  ∃ σ : Equiv.Perm (Option (Rung n)), let α := σ ∘ plot n; Covers α L i j ∧ Covers α K j i ∧
    ValidAt s α z t V ∧ readAt α z t V = Marker.invoice z u i j C

set_option maxHeartbeats 1600000 in
theorem Placed.place (h : Placed s z t u V L K C i j) (hz : 0 < z)
    (hc : Invariant C) (r : Rung n) (b : Bool) :
    Placed s z t u V L K C (Diagram.place r b i) (Diagram.place r b j) := by
  obtain ⟨σ,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨σ.trans (Equiv.optionCongr (Diagram.place r b)),h₁.place r b,h₂.place r b,h₃.reindex hz (Equiv.optionCongr (Diagram.place r b)),?_⟩
  change readAt ((Equiv.optionCongr (Diagram.place r b)) ∘ (σ ∘ plot n)) z t V = _
  rw [← pull_readAt hz,h₄,pull_invoice hz,hc r b]

theorem control (h : Placed s z t u V L K C i j)
    (hd : Domain s z t) (hp : 0 < s.limit)
    (hl : L.Nodup) (hk : K.Nodup) (hdis : Disjoint L.toFinset K.toFinset)
    (hv : Packets.Verified s V L K m e b) (htail : TailBound z t n V L m e') (hm : j ∉ M) :
    total (prune (discard M i j) (Marker.invoice z u i j C)) ≤
      t/s.limit * allowance b (degree M i) (Corner.outside M i j ∩ M).card +
        cash (if degree M i = 0 then e else e') := by
  obtain ⟨σ,h₁,h₂,h₃,h₄⟩ := h
  let α := σ ∘ plot n
  let P := occupied α L (discard M i j)
  let Q := occupied α K (discard M i j)
  have hP : P ⊆ L.toFinset := filter_subset _ _
  have hQ : Q ⊆ K.toFinset := filter_subset _ _
  have ht : total (prune (discard M i j) (readAt α z t (later m V))) ≤
      cash (if degree M i = 0 then e else e') := by
    split
    · have hvalid : ValidAt s α z t (later m V) := fun a ha => h₃ a (List.mem_filter.mp ha).1
      exact (prune_total _ _).trans (hvalid.bound.trans (cash_mono hv.2.2.1))
    next hd' =>
      have hcard : 0 < P.card := lt_of_lt_of_le (Nat.pos_of_ne_zero hd') (h₁.size hm)
      obtain ⟨i,hi⟩ := card_pos.mp hcard
      exact htail σ _ i (List.mem_toFinset.mp (hP hi)) (mem_filter.mp hi).2
  rw [← h₄]
  apply (estimate hv hd hp hl hk (fun a ha => List.mem_toFinset.mp (hP ha))
    (fun a ha => List.mem_toFinset.mp (hQ ha)) (hdis.mono hP hQ) ?_ ht).trans
  · exact add_le_add (mul_le_mul_of_nonneg_left
      (allowance_mono b (h₁.size hm) (h₂.more M)) (div_nonneg hd.nonneg hp.le)) le_rfl
  intro a ha
  rcases mem_union.mp ha with h|h <;> exact (mem_filter.mp h).2

theorem charged (h : Placed s z t u V L K C i j)
    (hn : 0 < n) (hd : Domain s z t) (hp : 0 < s.limit)
    (hl : L.Nodup) (hk : K.Nodup) (hdis : Disjoint L.toFinset K.toFinset)
    (hv : Packets.Verified s V L K m e b) (htail : TailBound z t n V L m e') (hb : Funding s b e e' z t u v A B r f) (hj : j ∈ links i) :
    Charged z u v A B r f C i j := by
  constructor
  · obtain ⟨α,_,_,_,he⟩ := h
    rw [← he]; exact read_iso hd.pos _ _ _
  intro M hm
  have ht := degree_le hn (insert j M) i
  rw [degree_insert hj hm] at ht
  exact (control h hd hp hl hk hdis hv htail hm).trans (hb.use (by omega : degree M i ≤ 3) j)

theorem redeem (hn : 0 < n) (hd : Domain s z t) (hp : 0 < s.limit)
    (hc : Invariant C) (ha : Charted n L K)
    (h₁ : Packets.Verified s V L K m e b) (h₂ : Packets.Verified s W K L m e b)
    (hL : TailBound z t n V L m e') (hK : TailBound z t n W K m e')
    (h₃ : Placed s z t u V L K C 0 (ex n))
    (h₄ : Placed s z t u W K L C (ex n) 0)
    (hb : Funding s b e e' z t u v A B r f) :
    CentreBound z u v A B r f C := by
  intro i j hj
  change Charged z u v A B r f C i j
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change Charged z u v A B r f C i (i-lattice n a)
    change i-lattice n a ∈ links i at hj
    have h := h₄.place hd.pos hc (i-lattice n a) a
    rw [place_zero,place_ex,sub_add_cancel] at h
    exact charged h hn hd hp ha.right ha.left ha.different.symm h₂ hK hb hj
  change Charged z u v A B r f C i (i+lattice n a)
  change i+lattice n a ∈ links i at hj
  have h := h₃.place hd.pos hc i a
  rw [place_zero,place_ex] at h
  exact charged h hn hd hp ha.left ha.right ha.different h₁ hL hb hj

open Slices

theorem coupon_bound {c : Chart} {T : Records} {F : ℕ → Rows}
    {w : List (ℕ × ℕ)} {k h : ℕ}
    (hn : 0 < n) (hd : Domain s z t) (htop : 0 < s.limit)
    (hc : Ready c T) (hlim : limited c) (hfit : c.Fits n)
    (hf : LocalMatch k F (kernelPlan h T)) (ha : Charted n L K)
    (h₁ : Packets.Verified s (forward w h k F T) L K m e b)
    (h₂ : Packets.Verified s (backward w h k F T) K L m e b)
    (hL : Test s w h k F T false L m e') (hK : Test s w h k F T true K m e')
    (hb : Funding s b e e' z t (rate w t) v A B r f) :
    CentreBound z (rate w t) v A B r f (centre n z t (Compact.expand (raw T))) := by
  obtain ⟨hp₁,hp₂⟩ := paid_channels hc hfit hd w h k F
  obtain ⟨he₁,he₂⟩ := both_channels hc hlim hfit hd.pos t w hf
  obtain ⟨hp,hq⟩ := both hc hfit hd hL hK
  exact redeem hn hd htop (invariant_copies _) ha h₁ h₂ hp hq
    ⟨Equiv.refl _,ha.lo,ha.hi,hp₁,he₁⟩ ⟨Equiv.refl _,ha.hi,ha.lo,hp₂,he₂⟩ hb

end Bilayer.Triplet.Cluster.Stamp.Contact
