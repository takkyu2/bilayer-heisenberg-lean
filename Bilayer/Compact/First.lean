module

public import Bilayer.Compact.Slice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # The three local series at the chosen horizontal bond -/

def accepted (c : Chart) (r : ℕ) (V : Parts) :=
  V.all fun a => (a.rows.all fun e => placed r e.2) && safeRows c (mark c r a.rows)

def seriesAt (c : Chart) (D r : ℕ) (f : Rows → Rows) (V : Parts) :=
  V.map fun a => weigh D a.deg (gathered (f (mark c r a.rows)))

def xP (c : Chart) (D : ℕ) := seriesAt c D origin (excludes right)
def yP (c : Chart) (D : ℕ) := seriesAt c D right (excludes origin)
def zP (c : Chart) (D : ℕ) := seriesAt c D origin (includes right)

def weak (c : Chart) (p q : ℕ) (V : Parts) :=
  V.all fun a => safeRows c a.rows && allHave p a.rows && allMiss q a.rows

def strong (c : Chart) (V : Parts) :=
  V.all fun a => safeRows c a.rows && allHave origin a.rows && allHave right a.rows

def checks (c : Chart) (D : ℕ) (V : Parts) :=
  accepted c origin V && accepted c right V && weak c origin right (xP c D V) &&
    weak c right origin (yP c D V) && strong c (zP c D V)

theorem weak_good {p q : ℕ} (h : weak c p q V) : Good c (pt p) (pt q) (expand V) := by
  apply good_iff.mpr
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have he := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true] at he
  exact ⟨⟨usable_table he.1.1,occupied_table he.1.2⟩,avoids_table he.2⟩

theorem strong_double (h : strong c V) : Double c (expand V) := by
  apply double_iff.mpr
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have he := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true] at he
  rw [← pt_origin,← pt_right]
  exact ⟨⟨usable_table he.1.1,occupied_table he.1.2⟩,occupied_table he.2⟩

theorem accepted_covered (hs : limited c) {r : ℕ} (h : accepted c r V) :
    covered c (pt r) (expand V) := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)
  change usable c (marked c (pt r) (table b.rows)) = true
  rw [← mark_eq hs h₁]
  exact usable_table h₂

theorem series_valid (hr : Range z t D) (n : ℕ) (c : Chart) (r : ℕ) (f : Rows → Rows) (V : Parts) :
    Valid n z t (expand (seriesAt c D r f V)) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  rw [layer_weigh]
  exact valid_measure hr _ _ _

theorem calc_seriesAt (hs : limited c) {r : ℕ} (h : accepted c r V)
    (f : Rows → Rows) (F : Batch → Batch) (he : ∀ T, table (f T) = F (table T))
    (D n : ℕ) (z t : ℝ) :
    calcSum n z t (expand (seriesAt c D r f V)) =
      calcSum n z t (formSeries D (F ∘ marked c (pt r)) (expand V)) := by
  simp only [calcSum,expand,seriesAt,formSeries,List.map_map,comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hp := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h a ha)).1
  rw [layer_weigh,val_measure,val_measure]
  have eq := value_gathered n z (f (mark c r a.rows))
  unfold value at eq
  rw [eq,he,mark_eq hs hp,read_sorted]
  rfl

end Bilayer.Triplet.Cluster.Diagram.Compact
