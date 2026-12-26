module

public import Bilayer.Diagram.Remainder

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # From the supplied centre to the actual vacuum column -/

def covered (c : Chart) (r : Cell) (A : Series) :=
  A.all fun a => usable c (marked c r a.entries)

def formSeries (D : ℕ) (f : Batch → Batch) (A : Series) : Series :=
  A.map fun a => measure D a.degree (sorted (f a.entries))

def firstSide (c : Chart) (D : ℕ) := formSeries D (outside east ∘ marked c 0)
def otherSide (c : Chart) (D : ℕ) := formSeries D (outside 0 ∘ marked c east)
def centreBond (c : Chart) (D : ℕ) := formSeries D (inside east ∘ marked c 0)

def ready (c : Chart) (D : ℕ) (A : Series) :=
  covered c 0 A && covered c east A && Good c 0 east (firstSide c D A) &&
    Good c east 0 (otherSide c D A) && Double c (centreBond c D A)
def edgeImage (c : Chart) (D : ℕ) (A : Series) :=
  response D (firstSide c D A) (otherSide c D A) (centreBond c D A)

variable {n D m : ℕ} {c : Chart} {A : Series} {g z t : ℝ}

theorem form_valid (hr : Range z t D) (n : ℕ) (f : Batch → Batch) (A : Series) :
    Valid n z t (formSeries D f A) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact valid_measure hr _ _ _

theorem form_calc {p : Cell} {f : Batch → Batch} {V : Op (Rung n)}
    (hz : 0 < z) (hc : c.Fits n) (ha : covered c p A) (t : ℝ) (D : ℕ)
    (hv : ∀ T, usable c T → read n z (f T) = V (read n z T)) :
    calcSum n z t (formSeries D (f ∘ marked c p) A) =
      V (hit (wrap n p) (centre n z t A)) := by
  simp only [calcSum,formSeries,centre,map_list_sum,List.map_map,comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a h
  have hu := List.all_eq_true.mp ha a h
  simp only [measure,read_sorted,hv _ hu,marked_exact hc hz,Layer.val,map_smul]

theorem compare_zero (hc : c.Fits n) : compareSites c n 0 :=
  fun _ ha => by rw [map_zero]; exact safe_zero hc ha

theorem compare_east (hc : c.Fits n) : compareSites c n east := fun _ => safe_east hc

theorem firstSide_eq (hc : c.Fits n) (hz : 0 < z) (ha : covered c 0 A) (t : ℝ) (D : ℕ) :
    calcSum n z t (firstSide c D A) = away (ex n) (hit 0 (centre n z t A)) := by
  rw [firstSide,form_calc (V:=away (ex n)) hz hc ha,map_zero]
  exact fun _ h => (split_mark (compare_east hc) h z).1

theorem otherSide_eq (hc : c.Fits n) (hz : 0 < z) (ha : covered c east A) (t : ℝ) (D : ℕ) :
    calcSum n z t (otherSide c D A) = away 0 (hit (ex n) (centre n z t A)) := by
  rw [otherSide,form_calc (V:=away 0) hz hc ha]
  · rfl
  intro T h
  have he := (split_mark (compare_zero hc) h z).1
  rwa [map_zero] at he

theorem centreBond_eq (hc : c.Fits n) (hz : 0 < z) (ha : covered c 0 A) (t : ℝ) (D : ℕ) :
    calcSum n z t (centreBond c D A) = hit (ex n) (hit 0 (centre n z t A)) := by
  rw [centreBond,form_calc (V:=hit (ex n)) hz hc ha,map_zero]
  exact fun _ h => (split_mark (compare_east hc) h z).2

theorem image_exact (hc : c.Fits n) (hz : 0 < z) (h : ready c D A) (t : ℝ) :
    copies n (calcSum n z t (edgeImage c D A)) =
      (2:ℂ) • vacuumColumn z (centre n z t A) := by
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,hx⟩,hy⟩,hw⟩ := h
  rw [edgeImage,calc_response hc hz t _ hx hy hw,
    ← formula hz (east_ne n) (firstSide_eq hc hz h₀ t D) (otherSide_eq hc hz h₁ t D)
      (centreBond_eq hc hz h₀ t D),
    map_smul,vacuum_eq z (show Invariant (centre n z t A) from invariant_copies _)]

def errorFee (c : Chart) (D m : ℕ) (A : Series) :=
  remainderFee D m c A (edgeImage c D A)

def within (m : ℕ) (A : Series) :=
  A.all fun a => decide (0 < a.degree ∧ a.degree ≤ m+1)

theorem error_le (hr : Range z t D) (hc : c.Fits n)
    (ht : 0 < t) (hg : t⁻¹ = 48*g) (hw : within m A) (h : ready c D A) :
    total (residual g z (centre n z t A)) ≤
      (Fintype.card (Rung n):ℝ) * (cash (errorFee c D m A)/24) := by
  simp only [within,List.all_eq_true,decide_eq_true_eq] at hw
  refine residual_le hr hc ht hg hw ?_ (image_exact hc hr.pos h t)
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨_,hx⟩,hy⟩,hz⟩ := h
  exact valid_response hr hc hx hy hz (form_valid hr _ _ _) (form_valid hr _ _ _)
    (form_valid hr _ _ _)

end Bilayer.Triplet.Cluster.Diagram
