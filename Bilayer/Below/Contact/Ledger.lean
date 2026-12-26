module

public import Bilayer.Below.Contact.Approve

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


/-! Accounting in terms of the same six labelled reports that are
used for the residual, including their ordering. -/

open Slices

def contracted (s : Units) (m : ℕ) (A B : List Gates.Fee) :=
  Gates.after m ((multiplyPrices A B).map fun a => (a.1, s.Q * a.2 / s.P + 1))

theorem contracted_eq (s : Units) (m : ℕ) (X Y : Plan) :
    prices s (later m (couple erase X Y)) = contracted s m (prices s X) (prices s Y) := by
  rw [Gates.prices_later]
  unfold contracted
  simp only [prices,couple,multiplyPrices,List.map_flatMap,List.flatMap_map,List.map_map,
    comp_def,blendPrice,Weighted.erase,Weighted.reduce,timesItem]

theorem checked {s : Units} {J L : List ℕ} {h k m e : ℕ}
    {T : Records} {F : ℕ → Rows} {v : List (ℕ × ℕ)}
    {a b c w : List Gates.Report} {A B : List Gates.Fee} {rev : Bool}
    (ha : Gates.listPrice s J (fresh h (xs T)) = a)
    (hb : Gates.listPrice s J (fresh h (ys T)) = b)
    (hc : Gates.listPrice s J (fresh h (ws T)) = c)
    (hw : Gates.listPrice s J (reprice (separate (early k F)) ++ later k (cutZ (fresh h (ws T)))) = w)
    (hA : prices s (fresh h (xs T)) = A)
    (hB : prices s (fresh h (ys T)) = B)
    (hf : feasible s v (if rev then b else a) (if rev then a else b)
      c w (contracted s k A B) L m e) :
    Approval s J v h k F T rev L m e := by
  cases rev <;>
    simp only [Approval,quote,contracted_eq,ha,hb,hc,hw,hA,hB,Bool.false_eq_true,↓reduceIte] at hf ⊢ <;>
    exact hf

open Translation
variable {n m : ℕ} {i j r : Rung n} {M : Finset (Rung n)}
variable {α : Cell → Option (Rung n)} {L K : List ℕ}

variable {z u v t A B r : ℝ} {s : Weighted.Units} {V W : Plan} {C : BellVec n}
variable {e e' : ℕ} {b : Rates} {f : ℕ → ℝ}

theorem redeemed {J : List ℕ} {c : Chart} {T : Records} {F : ℕ → Rows}
    {w : List (ℕ × ℕ)} {k h : ℕ}
    (hn : 0 < n) (hd : Domain s z t) (htop : 0 < s.limit)
    (hc : Ready c T) (hlim : limited c) (hfit : c.Fits n)
    (hf : LocalMatch k F (kernelPlan h T)) (ha : Charted n L K)
    (h₁ : Packets.Verified s (forward w h k F T) L K m e b)
    (h₂ : Packets.Verified s (backward w h k F T) K L m e b)
    (hL : Approval s J w h k F T false L m e') (hK : Approval s J w h k F T true K m e')
    (hb : Funding s b e e' z t (rate w t) v A B r f) :
    CentreBound z (rate w t) v A B r f (centre n z t (Compact.expand (raw T))) := by
  obtain ⟨hp₁,hp₂⟩ := paid_channels hc hfit hd w h k F
  obtain ⟨he₁,he₂⟩ := both_channels hc hlim hfit hd.pos t w hf
  obtain ⟨hp,hq⟩ := assured hc hfit hd hL hK
  exact redeem hn hd htop (invariant_copies _) ha h₁ h₂ hp hq
    ⟨Equiv.refl _,ha.lo,ha.hi,hp₁,he₁⟩ ⟨Equiv.refl _,ha.hi,ha.lo,hp₂,he₂⟩ hb


end Bilayer.Triplet.Cluster.Stamp.Contact
