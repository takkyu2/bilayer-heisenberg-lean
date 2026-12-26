module

public import Bilayer.Diagram.Fee
public import Bilayer.Diagram.Canonical

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Finite layers of the reference and its edge polynomial -/

structure Layer where
  degree : ℕ
  entries : Batch
  fee : ℕ

abbrev Series := List Layer
def measure (D j : ℕ) (T : Batch) : Layer := ⟨j,T,batchFee D j T⟩

def Layer.val (n : ℕ) (z t : ℝ) (a : Layer) : BellVec n :=
  ((t:ℂ)^a.degree) • read n z a.entries
def calcSum (n : ℕ) (z t : ℝ) (A : Series) : BellVec n := (A.map (Layer.val n z t)).sum
def billSum (A : Series) := (A.map Layer.fee).sum
def Valid (n : ℕ) (z t : ℝ) (A : Series) : Prop :=
  ∀ a ∈ A, total (a.val n z t) ≤ cash a.fee
def tally (D : ℕ) (A : Series) := A.map fun a => measure D a.degree a.entries
def signs (A : Series) := A.map fun a => (⟨a.degree,times (-1) a.entries,a.fee⟩ : Layer)
def both (a b : Layer) : Layer :=
  ⟨a.degree+b.degree,binary a.entries b.entries,productFee a.fee b.fee⟩
def multiply (A B : Series) : Series := A.flatMap fun a => B.map (both a)

variable {n D : ℕ} {z t : ℝ} {A B : Series}

@[simp] theorem calc_nil (n : ℕ) (z t : ℝ) : calcSum n z t [] = 0 := rfl
theorem calc_cons (n : ℕ) (z t : ℝ) (a : Layer) (A : Series) :
    calcSum n z t (a::A) = a.val n z t + calcSum n z t A := rfl

theorem calc_append (n : ℕ) (z t : ℝ) (A B : Series) :
    calcSum n z t (A++B) = calcSum n z t A + calcSum n z t B := by simp [calcSum]

theorem val_measure (n : ℕ) (z t : ℝ) (j : ℕ) (T : Batch) (D : ℕ) :
    (measure D j T).val n z t = ((t:ℂ)^j) • read n z T := rfl

theorem calc_tally (n : ℕ) (z t : ℝ) (D : ℕ) (A : Series) :
    calcSum n z t (tally D A) = calcSum n z t A := by
  simp [calcSum,tally,Layer.val,measure,comp_def]
  rfl

theorem valid_measure (h : Range z t D) (n j : ℕ) (T : Batch) :
    total ((measure D j T).val n z t) ≤ cash (measure D j T).fee := by
  rw [val_measure,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  exact batch_le h j T

theorem valid_tally (h : Range z t D) (n : ℕ) (A : Series) :
    Valid n z t (tally D A) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact valid_measure h _ _ _

theorem Valid.append (ha : Valid n z t A) (hb : Valid n z t B) : Valid n z t (A++B) := by
  intro a h
  exact (List.mem_append.mp h).elim (ha a) (hb a)

theorem Valid.total_le (h : Valid n z t A) : total (calcSum n z t A) ≤ cash (billSum A) := by
  induction A with
  | nil => simp [billSum]
  | cons a A ih =>
    rw [calc_cons,billSum,List.map_cons,List.sum_cons,cash_add]
    exact (total_add _ _).trans (add_le_add (h _ List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

theorem calc_signs (n : ℕ) (z t : ℝ) (A : Series) :
    calcSum n z t (signs A) = -calcSum n z t A := by
  induction A with
  | nil => simp [signs]
  | cons a A ih =>
    rw [signs,List.map_cons,← signs,calc_cons,ih,calc_cons]
    simp [Layer.val,read_times,add_comm]

theorem Valid.signs' (h : Valid n z t A) : Valid n z t (signs A) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simpa [Layer.val,read_times] using h b hb

theorem val_both (n : ℕ) (z t : ℝ) (a b : Layer) :
    (both a b).val n z t = a.val n z t * b.val n z t := by
  simp only [Layer.val,both,read_binary,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm ((t:ℂ)^a.degree)]

theorem calc_multiply (n : ℕ) (z t : ℝ) (A B : Series) :
    calcSum n z t (multiply A B) = calcSum n z t A * calcSum n z t B := by
  induction A with
  | nil => simp [multiply]
  | cons a A ih =>
    rw [multiply,List.flatMap_cons,← multiply,calc_append,ih,calc_cons,add_mul]
    simp only [calcSum,List.map_map,comp_def,val_both,mulL]

theorem Valid.multiply' (ha : Valid n z t A) (hb : Valid n z t B) :
    Valid n z t (multiply A B) := by
  intro v hv
  obtain ⟨a,h,hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp hv
  rw [val_both]
  exact (total_mul _ _).trans ((mul_le_mul (ha a h) (hb b k)
    (total_nonneg _) (cash_nonneg _)).trans (cash_product ..))

end Bilayer.Triplet.Cluster.Diagram
