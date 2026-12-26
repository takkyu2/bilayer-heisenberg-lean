module

public import Bilayer.Below.Contact.Report
public import Bilayer.Stamp.Reindex

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}


/-! One occupied neighbour is sufficient. Clip every low-order factor
before taking products. Retain the original bound for the unexpanded
trace tail. The full expression being bounded still uses the original
lists and the original multiplication. -/

variable {X Y Z U H : Plan} {v : List (ℕ × ℕ)}

theorem down (h : ValidAt s α z t (inject V)) :
    ValidAt s (reindex α Nat.succ) z t V := by
  intro a ha
  have he := h (rename Nat.succ a) (List.mem_map_of_mem ha)
  simpa only [dot,rename,change_amount] using he

theorem usual (h : ValidAt s α z t (inject V)) (D : Finset R) :
    Report (reindex α Nat.succ) z t D V (prices s V) := ordinary (down h) D

def schedule (s : Units) (v : List (ℕ × ℕ)) (x y b w : List (ℕ × ℕ)) :=
  let leg := prices s (legPlan origin)
  multiplyPrices x leg ++
    multiplyPrices x leg ++
    multiplyPrices y leg ++
    multiplyPrices (prices s [seedItem] ++ (x ++ y ++ b ++ multiplyPrices x y)) y ++
    multiplyPrices (w ++ prices s (reservePlan v) ++ multiplyPrices y w) leg

def forecast (s : Units) (k : ℕ) (v : List (ℕ × ℕ)) (X Y Z U H : Plan) :=
  schedule s v (clipped k s X) (clipped k s Y) (clipped k s Z)
    (clipped k s U ++ prices s H)

theorem forecast_ok (hd : Domain s z t) (hk : α (pt (k+1)) ∈ D)
    (h₀ : k ≠ origin) (h₁ : k ≠ right) (hr : k ≠ r)
    (hs : ValidAt s α z t (inject [seedItem]))
    (hp : ValidAt s α z t (inject (reservePlan v)))
    (hw : ValidAt s α z t (inject H))
    (hL : ValidAt s α z t (legPlan p))
    (hR : ValidAt s α z t (legPlan r)) (X Y Z U : Plan) :
    Report α z t D (stencil p r v X Y Z (U++H)) (forecast s k v X Y Z U H) := by
  have h : reindex α Nat.succ (pt k) ∈ D := by rw [reindex_pt]; exact hk
  have hl : Report α z t D (legPlan p) (prices s (legPlan origin)) := ordinary hL D
  have hu : Report α z t D (legPlan r) (prices s (legPlan origin)) := ordinary hR D
  have hx := Report.base hd h X
  have hy := Report.base hd h Y
  have hz := Report.base hd h Z
  have a := Report.turn hd h X h₀ h₁
  have b := Report.turn hd h Y h₀ h₁
  have w := (Report.base hd h U).append (usual hw D)
  have M := ((hx.sub.append hy.sub).append hz.sub).append (hx.mul hy)
  have hy' : Report α z t D (sent r Y) (clipped k s Y) := by
    apply clipped_ok hd (labelled r) _ Y
    simpa [labelled,Ne.symm hr] using hk
  have N := ((w.append (usual hp D).sub).append (hy.mul w).sub).inject
  exact ((((hx.inject.mul hu).append (a.inject.mul hl)).append (b.inject.mul hu)).append
    ((((usual hs D).append M).inject.mul hy').sub)).append (N.mul hl)

def TailBound (z t : ℝ) (n : ℕ) (V : Plan) (L : List ℕ) (m e : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Option (Rung n))) (D : Finset (Option (Rung n))) (i : ℕ),
    i ∈ L → (σ ∘ plot n) (pt i) ∈ D →
    total (prune D (readAt (σ ∘ plot n) z t (later m V))) ≤ cash e

def Check (s : Units) (v : List (ℕ × ℕ)) (X Y Z U H : Plan) (L : List ℕ) (m e : ℕ) :=
  ∀ i ∈ L, 0 < i ∧ i-1 ≠ origin ∧ i-1 ≠ right ∧
    ((tail m (forecast s (i-1) v X Y Z U H)).map Prod.snd).sum ≤ e

theorem tail_ok (hd : Domain s z t) (hR : r = origin ∨ r = right)
    (hw : Paid s n z t H) {L : List ℕ} {e : ℕ} (hc : Check s v X Y Z U H L m e) (p : ℕ) :
    TailBound z t n (stencil p r v X Y Z (U++H)) L m e := by
  have hs : Paid s n z t [seedItem] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact item_paid hd _ _ _
  intro σ D i hi h
  obtain ⟨hi₀,h₀,h₁,hc⟩ := hc i hi
  have he : (σ ∘ plot n) (pt (i-1+1)) ∈ D := by rwa [Nat.sub_add_cancel hi₀]
  have k : i-1 ≠ r := hR.elim (fun h => h.symm ▸ h₀) (fun h => h.symm ▸ h₁)
  have b := forecast_ok hd he h₀ h₁ k ((up_valid hs).reindex hd.pos σ)
    ((up_valid (reserve_valid hd n v)).reindex hd.pos σ)
    ((up_valid hw).reindex hd.pos σ) ((leg_valid hd n p).reindex hd.pos σ)
    ((leg_valid hd n r).reindex hd.pos σ) X Y Z U
  exact (b.tail_bound m).trans (cash_mono hc)

end Bilayer.Triplet.Cluster.Stamp.Contact
