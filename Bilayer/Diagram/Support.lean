module

public import Bilayer.Diagram.Layer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Local support checks for a finite list of layers -/

variable {A B : Series} {c : Chart} {n : ℕ} {z t : ℝ} {T U : Batch}

def Good (c : Chart) (p r : Cell) (A : Series) :=
  A.all fun a => usable c a.entries && occupied p a.entries && avoids r a.entries
def Double (c : Chart) (A : Series) :=
  A.all fun a => usable c a.entries && occupied 0 a.entries && occupied east a.entries

theorem good_iff {p r : Cell} : Good c p r A ↔ ∀ a ∈ A,
    (usable c a.entries ∧ occupied p a.entries) ∧ avoids r a.entries := by
  simp only [Good,List.all_eq_true,Bool.and_eq_true]

theorem double_iff : Double c A ↔ ∀ a ∈ A,
    (usable c a.entries ∧ occupied 0 a.entries) ∧ occupied east a.entries := by
  simp only [Double,List.all_eq_true,Bool.and_eq_true]

theorem usable_iff : usable c T ↔ ∀ e ∈ T, ok c e.2 := List.all_eq_true
theorem occupied_iff (p : Cell) : occupied p T ↔ ∀ e ∈ T, p ∈ ends e.2 := by
  simp only [occupied,List.all_eq_true,decide_eq_true_eq]
theorem avoids_iff (p : Cell) : avoids p T ↔ ∀ e ∈ T, p ∉ ends e.2 := by
  simp only [avoids,List.all_eq_true,decide_eq_true_eq]

theorem filled_read (n : ℕ) (z : ℝ) (p : Cell) (h : occupied p T) :
    Filled (wrap n p) (read n z T) := by
  rw [occupied_iff] at h
  induction T with
  | nil => simp [Filled]
  | cons e T ih =>
    simp only [List.forall_mem_cons] at h
    rw [read_cons]
    apply Filled.add _ (ih h.2)
    rw [Filled,map_smul,localNet,weave_filled z (wrap n) h.1]

theorem clear_read (hc : c.Fits n) (z : ℝ) (p : Cell) (hp : p = 0 ∨ p = east)
    (h : usable c T) (ha : avoids p T) : Clear (wrap n p) (read n z T) := by
  rw [usable_iff] at h
  rw [avoids_iff] at ha
  induction T with
  | nil => simp [Clear]
  | cons e T ih =>
    simp only [List.forall_mem_cons] at h ha
    have hl : Clear (wrap n p) (localNet n z e.2) := by
      rcases hp with rfl | rfl
      · rw [map_zero]; exact local_left hc h.1 ha.1 z
      exact local_right hc h.1 ha.1 z
    rw [read_cons,Clear,map_add,map_smul,hl,ih h.2 ha.2,smul_zero,add_zero]

theorem usable_binary (h : usable c T) (h' : usable c U) : usable c (binary T U) := by
  rw [usable_iff]
  intro e he
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact ok_append.mpr ⟨usable_iff.mp h _ ha,usable_iff.mp h' _ hb⟩

theorem occupied_binary (h : occupied 0 T) (h' : occupied east U) :
    occupied 0 (binary T U) ∧ occupied east (binary T U) := by
  constructor <;> rw [occupied_iff] <;> intro e he <;>
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he <;>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  · simpa only [ends,List.flatMap_append,List.mem_append] using
      (Or.inl ((occupied_iff _).mp h a ha) : 0 ∈ ends a.2 ∨ 0 ∈ ends b.2)
  simpa only [ends,List.flatMap_append,List.mem_append] using
    (Or.inr ((occupied_iff _).mp h' b hb) : east ∈ ends a.2 ∨ east ∈ ends b.2)

theorem double_multiply (h : Good c 0 east A) (h' : Good c east 0 B) :
    Double c (multiply A B) := by
  rw [double_iff]
  intro e he
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  have ha' := good_iff.mp h _ ha
  have hb' := good_iff.mp h' _ hb
  have ht := occupied_binary ha'.1.2 hb'.1.2
  exact ⟨⟨usable_binary ha'.1.1 hb'.1.1,ht.1⟩,ht.2⟩

end Bilayer.Triplet.Cluster.Diagram
