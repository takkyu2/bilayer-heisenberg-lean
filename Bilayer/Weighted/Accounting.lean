module

public import Bilayer.Weighted.Plan

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Coefficients and their interpretation at one edge -/

def Item.eval (n : ℕ) (z t : ℝ) (a : Item) := ((t:ℂ)^a.deg) • value n z a.rows
def interpret (n : ℕ) (z t : ℝ) (V : Plan) := (V.map (Item.eval n z t)).sum

def Item.Paid (s : Units) (n : ℕ) (z t : ℝ) (a : Item) :=
  total (a.eval n z t) ≤ cash (a.price s)

def Paid (s : Units) (n : ℕ) (z t : ℝ) (V : Plan) := ∀ a ∈ V, a.Paid s n z t

theorem calc_eq (s : Units) (n : ℕ) (z t : ℝ) (V : Plan) :
    calcSum n z t (runPlan s V) = interpret n z t V := by
  simp only [calcSum,runPlan,Compact.expand,realize,List.map_map,comp_def,interpret]
  rfl

theorem paid_iff : Paid s n z t V ↔ Valid n z t (runPlan s V) := by
  simp only [Valid,runPlan,Compact.expand,realize,List.forall_mem_map,Paid]
  rfl

theorem Paid.append (h : Paid s n z t V) (h' : Paid s n z t W) :
    Paid s n z t (V ++ W) := fun a ha => (List.mem_append.mp ha).elim (h a) (h' a)

theorem Paid.neg (h : Paid s n z t V) : Paid s n z t (flipSign V) := by
  rw [paid_iff,runPlan_flip]
  exact (paid_iff.mp h).signs'

theorem Paid.mul (h : Paid s n z t V) (h' : Paid s n z t W) :
    Paid s n z t (timesPlan V W) := by
  rw [paid_iff,runPlan_times]
  exact (paid_iff.mp h).multiply' (paid_iff.mp h')

theorem Paid.turn (h : Paid s n z t V) (hc : c.Fits n) (hz : 0 < z)
    (h' : ∀ a ∈ V, usable c (table a.rows)) : Paid s n z t (rotateEnds V) := by
  rw [paid_iff,runPlan_rotate]
  exact (paid_iff.mp h).permute hc hz (by
    simp only [runPlan,Compact.expand,realize,List.forall_mem_map]
    exact h')

theorem calc_cons' (n : ℕ) (z t : ℝ) (a : Item) (V : Plan) :
    interpret n z t (a::V) = a.eval n z t + interpret n z t V := rfl

@[simp] theorem calc_empty (n : ℕ) (z t : ℝ) : interpret n z t [] = 0 := rfl

theorem calc_join (n : ℕ) (z t : ℝ) (V W : Plan) :
    interpret n z t (V++W) = interpret n z t V + interpret n z t W := by simp [interpret]

def sampleRate : Units := ⟨3,4,1,264⟩

theorem calc_minus' (n : ℕ) (z t : ℝ) (V : Plan) :
    interpret n z t (flipSign V) = -interpret n z t V := by
  rw [← calc_eq sampleRate,runPlan_flip,calc_signs,calc_eq]

theorem calc_product' (n : ℕ) (z t : ℝ) (V W : Plan) :
    interpret n z t (timesPlan V W) = interpret n z t V * interpret n z t W := by
  rw [← calc_eq sampleRate,runPlan_times,calc_multiply,calc_eq,calc_eq]

theorem calc_turn (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (h : ∀ a ∈ V, usable c (table a.rows)) :
    interpret n z t (rotateEnds V) = shift 0 (ex n) (interpret n z t V) := by
  rw [← calc_eq sampleRate,runPlan_rotate,calc_permuted hc hz,calc_eq]
  simp only [runPlan,Compact.expand,realize,List.forall_mem_map]
  exact h

theorem eval_product (n : ℕ) (z t : ℝ) (a b : Item) :
    (timesItem a b).eval n z t = a.eval n z t * b.eval n z t := by
  rw [Item.eval,Item.eval,Item.eval,value,value,value,timesItem]
  simp only [table_tensor,read_binary,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm]

theorem Item.Paid.mul (ha : a.Paid s n z t) (hb : b.Paid s n z t) :
    (timesItem a b).Paid s n z t := by
  rw [Paid,eval_product]
  exact (total_mul _ _).trans
    ((mul_le_mul ha hb (total_nonneg _) (cash_nonneg _)).trans (cash_product ..))

theorem item_paid (hr : Domain s z t) (n j : ℕ) (T : Rows) : (item j T).Paid s n z t :=
  valid_item hr n j T

end Bilayer.Triplet.Cluster.Diagram.Weighted
