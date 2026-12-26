module

public import Bilayer.Below.Contact.Watch
public import Bilayer.Below.Contact.Redeem

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}


open Slices
variable {X Y Z U H : Plan} {v : List (ℕ × ℕ)} {J : List ℕ}

def charges (s : Units) (v : List (ℕ × ℕ)) (x y b w : List Gates.Report)
    (a : List Gates.Fee) (k : ℕ) :=
  schedule s v (surviving k x) (surviving k y) (surviving k b)
    (surviving k w ++ a)

def feasible (s : Units) (v : List (ℕ × ℕ)) (x y b w : List Gates.Report)
    (a : List Gates.Fee) (L : List ℕ) (m e : ℕ) :=
  ∀ i ∈ L, 0 < i ∧ i-1 ≠ origin ∧ i-1 ≠ right ∧
    ((tail m (charges s v x y b w a (i-1))).map Prod.snd).sum ≤ e

def quote (s : Units) (v : List (ℕ × ℕ)) (J : List ℕ) (X Y Z U H : Plan) :=
  feasible s v (Gates.listPrice s J X) (Gates.listPrice s J Y)
    (Gates.listPrice s J Z) (Gates.listPrice s J U) (prices s H)

theorem charges_ok (J : List ℕ) (hd : Domain s z t) (hk : α (pt (k+1)) ∈ D)
    (h₀ : k ≠ origin) (h₁ : k ≠ right) (hr : k ≠ r)
    (hs : ValidAt s α z t (inject [seedItem]))
    (hp : ValidAt s α z t (inject (reservePlan v)))
    (hw : ValidAt s α z t (inject H))
    (hL : ValidAt s α z t (legPlan p))
    (hR : ValidAt s α z t (legPlan r)) (X Y Z U : Plan) :
    Report α z t D (stencil p r v X Y Z (U++H)) (charges s v (Gates.listPrice s J X)
      (Gates.listPrice s J Y) (Gates.listPrice s J Z) (Gates.listPrice s J U) (prices s H) k) := by
  have h : reindex α Nat.succ (pt k) ∈ D := by rw [reindex_pt]; exact hk
  have hl : Report α z t D (legPlan p) (prices s (legPlan origin)) := ordinary hL D
  have hu : Report α z t D (legPlan r) (prices s (legPlan origin)) := ordinary hR D
  have hx := saved hd h J X
  have hy := saved hd h J Y
  have hz := saved hd h J Z
  have a := turned hd h J X h₀ h₁
  have b := turned hd h J Y h₀ h₁
  have w := (saved hd h J U).append (usual hw D)
  have M := ((hx.sub.append hy.sub).append hz.sub).append (hx.mul hy)
  have hy' := directed hd hk J Y hr
  have N := ((w.append (usual hp D).sub).append (hy.mul w).sub).inject
  exact ((((hx.inject.mul hu).append (a.inject.mul hl)).append (b.inject.mul hu)).append
    ((((usual hs D).append M).inject.mul hy').sub)).append (N.mul hl)

theorem quoted (hd : Domain s z t) (hR : r = origin ∨ r = right)
    (hw : Paid s n z t H) {L : List ℕ} {e : ℕ} (hc : quote s v J X Y Z U H L m e) (p : ℕ) :
    TailBound z t n (stencil p r v X Y Z (U++H)) L m e := by
  have hs : Paid s n z t [seedItem] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact item_paid hd _ _ _
  intro σ D i hi h
  obtain ⟨hi₀,h₀,h₁,hc⟩ := hc i hi
  have he : (σ ∘ plot n) (pt (i-1+1)) ∈ D := by rwa [Nat.sub_add_cancel hi₀]
  have k : i-1 ≠ r := hR.elim (fun h => h.symm ▸ h₀) (fun h => h.symm ▸ h₁)
  have b := charges_ok J hd he h₀ h₁ k ((up_valid hs).reindex hd.pos σ)
    ((up_valid (reserve_valid hd n v)).reindex hd.pos σ)
    ((up_valid hw).reindex hd.pos σ) ((leg_valid hd n p).reindex hd.pos σ)
    ((leg_valid hd n r).reindex hd.pos σ) X Y Z U
  exact (b.tail_bound m).trans (cash_mono hc)

def Approval (s : Units) (J : List ℕ) (v : List (ℕ × ℕ)) (h k : ℕ) (F : ℕ → Rows)
    (T : Records) (rev : Bool) (L : List ℕ) (m e : ℕ) :=
  let X := fresh h (xs T)
  let Y := fresh h (ys T)
  let Z := fresh h (ws T)
  let U := reprice (separate (early k F)) ++ later k (cutZ Z)
  let H := later k (couple erase X Y)
  quote s v J (if rev then Y else X) (if rev then X else Y) Z U H L m e

theorem assured {c : Chart} {T : Records} {v : List (ℕ × ℕ)} {h e : ℕ}
    {L K : List ℕ} {F : ℕ → Rows}
    (hc : Ready c T) (hf : c.Fits n) (hd : Domain s z t)
    (hp : Approval s J v h k F T false L m e)
    (hq : Approval s J v h k F T true K m e) :
    TailBound z t n (forward v h k F T) L m e ∧
    TailBound z t n (backward v h k F T) K m e := by
  obtain ⟨ha,hb,_⟩ := hc.ends
  have hx := side_reprice (side_bands ha h)
  have hy := side_reprice (side_bands hb h)
  have px : Paid s n z t (fresh h (xs T)) := paid_reprice hd _ _
  have py : Paid s n z t (fresh h (ys T)) := paid_reprice hd _ _
  have hz := (paid_matched hf hd hx hy px py).1
  have hw : Paid s n z t (later k (couple erase (fresh h (xs T)) (fresh h (ys T)))) :=
    fun a he => hz a (List.mem_filter.mp he).1
  unfold Approval at hp hq
  simp only [Bool.false_eq_true,↓reduceIte] at hp hq
  unfold forward backward channel
  simp only [show Nat.beq origin origin = true by decide,show Nat.beq right origin = false by decide,
    Bool.false_eq_true,↓reduceIte]
  simp only [tracePlan,rawLoss,later,List.filter_append,← List.append_assoc]
  exact ⟨quoted hd (Or.inr rfl) hw hp origin,quoted hd (Or.inl rfl) hw hq right⟩


end Bilayer.Triplet.Cluster.Stamp.Contact
