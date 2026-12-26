module

public import Bilayer.Layer.Fringe

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY (Op adOp ev)
open XY.Square.Strand
open scoped Matrix.Norms.L2Operator

variable {S : Finset (Vertex n)} {A : Op (Vertex n)} {a : ℝ}

theorem many {ι : Type} (s : Finset ι) (c : ι → ℝ) (F : ι → Op (Vertex n))
    (h : ∀ i, Pack (Vertex n) k (c i) (F i)) :
    Pack (Vertex n) k (∑ i ∈ s, c i) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Pack.zero (X:=Vertex n) k)
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

theorem local_step (u : Wave (box n g)) (hg : g ≤ 4)
    (hs : S.card ≤ k) (h : OnSites S A) (ha : ‖A‖ ≤ a) :
    Pack (Vertex n) (k+1) (8*k*a) (adOp (shifted u) A) := by
  have hm : (∑ d, (box n g).w d) ≤ 8 := by
    have hv : max g 0 ≤ 4 := max_le hg (by norm_num)
    by_cases hn : n = 0 <;> norm_num [box,Bilayer.cost,Fin.sum_univ_five,hn] <;> linarith
  rw [step_eq,Fintype.sum_prod_type,sum_comm]
  refine (many _ _ _ (step_dir hs h ha)).bound ?_
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans ha))

theorem pack_step (u : Wave (box n g)) (hg : g ≤ 4)
    (h : Pack (Vertex n) k a A) : Pack (Vertex n) (k+1) (8*k*a) (adOp (shifted u) A) := by
  induction h with
  | atom s hs h ha => exact local_step u hg hs h ha
  | add _ _ h g => rw [XY.ad_linear,mul_add]; exact h.add g
  | scale z _ h => rw [XY.ad_smul,mul_left_comm _ ‖z‖]; exact .scale z h
  | bound _ _ h => exact h.bound (by gcongr)

theorem field_budget (i : Vertex n) : ‖Pole.field (Pole.pulse i)‖ ≤ 1 := by
  have hf : Pole.field (Pole.pulse i) = zBit i := by simp [Pole.field,Pole.pulse,ite_smul]
  rw [hf]
  apply XY.Square.Pulse.norm_by_mass zero_le_one
  intro v
  rw [one_pow,one_mul]
  apply sum_le_sum
  intro σ _
  rw [zBit_apply,norm_mul]
  cases σ i <;> simp [spin]

theorem packed (u : Wave (box n g)) (hg : g ≤ 4) (i : Vertex n) (k : ℕ) :
    Pack (Vertex n) (k+1) (2*XY.Square.Bands.cost k) (nested u (pulse i) k) := by
  induction k with
  | zero =>
    rw [show 2*XY.Square.Bands.cost 0=1 by norm_num [XY.Square.Bands.cost]]
    refine .atom {i} (by simp) ?_ (field_budget i)
    have h : localized (· ∈ ({i} : Finset (Vertex n))) (Pole.field (Pole.pulse i)) :=
      field_support (fun j hj => by simpa [pulse] using hj)
    exact fun j hj b => (h j hj b).symm
  | succ k ih =>
    rw [show 2*XY.Square.Bands.cost (k+1) =
        8*((k+1:ℕ):ℝ)*(2*XY.Square.Bands.cost k) from by
          simp only [XY.Square.Bands.cost,pow_succ,Nat.factorial_succ,Nat.cast_mul]; ring,
      nested,Function.iterate_succ_apply']
    exact pack_step u hg ih

end Bilayer.Layer
