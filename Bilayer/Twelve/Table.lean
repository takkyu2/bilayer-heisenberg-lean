module

public import Bilayer.Twelve.Route

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The projected integer matrices -/

abbrev Table (r : ℕ) := Fin r → Fin r → ℤ

def evalQ {r : ℕ} (M : Table r) (v : Fin r → ℝ) :=
  ∑ i, ∑ j, (M i j:ℝ) * v i * v j

theorem evalQ_add {r : ℕ} (M N : Table r) (v : Fin r → ℝ) :
    evalQ (M+N) v = evalQ M v + evalQ N v := by
  simp only [evalQ,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

theorem evalQ_smul {r : ℕ} (a : ℤ) (M : Table r) (v : Fin r → ℝ) :
    evalQ (a • M) v = a * evalQ M v := by
  simp only [evalQ,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_sum,mul_assoc]

theorem evalQ_list {r : ℕ} {α : Type} (L : List α) (F : α → Table r) (v : Fin r → ℝ) :
    evalQ (L.map F).sum v = (L.map fun a => evalQ (F a) v).sum := by
  induction L with
  | nil => simp [evalQ]
  | cons a l ih => rw [List.map_cons,List.sum_cons,evalQ_add,ih,List.map_cons,List.sum_cons]

namespace Route

def cell (p : Route) (m k : ℕ) : Table p.size := fun i j =>
  if p.index m = i.val ∧ p.index k = j.val then p.coeff m * p.coeff k else 0

def matrix (p : Route) (w : Mask4) : Table p.size :=
  (balanced.map fun m => p.cell m (act w m)).sum

def block (p : Route) (L : Hamilton) : Table p.size :=
  (L.map fun t => t.1 • p.matrix t.2).sum

def restrict (p : Route) (v : Bits → ℝ) := fun i : Fin p.size => p.pull v i

variable {p : Route} {v : Bits → ℝ} {m k : ℕ}

theorem cell_present {r : ℕ} (i j : Fin r) (z : ℤ) (f : Fin r → Fin r → ℝ) :
    ∑ a, ∑ b, ((if i.val = a.val ∧ j.val = b.val then z else 0 : ℤ):ℝ) * f a b =
      z * f i j := by
  simp [Fin.val_inj,ite_and,ite_mul,Int.cast_ite]

theorem cell_absent (p : Route) (h : p.coeff m * p.coeff k = 0) : p.cell m k = 0 := by
  ext i j
  simp [cell,h]

theorem eval_cell (p : Route) (v : Bits → ℝ) (m k : ℕ) :
    evalQ (p.cell m k) (p.restrict v) =
      ((p.coeff m:ℝ)*p.pull v (p.index m)) * (p.coeff k*p.pull v (p.index k)) := by
  by_cases hm : p.index m < p.size
  · by_cases hk : p.index k < p.size
    · unfold evalQ cell
      simp only [mul_assoc]
      have h := cell_present (⟨_,hm⟩ : Fin p.size) (⟨_,hk⟩ : Fin p.size)
        (p.coeff m * p.coeff k) (fun i j => p.restrict v i * p.restrict v j)
      rw [h,Int.cast_mul]
      simp only [restrict]; ring
    have hz : p.coeff k = 0 := by simp [coeff,hk]
    rw [cell_absent p (by rw [hz,mul_zero]),hz]; simp [evalQ]
  have hz : p.coeff m = 0 := by simp [coeff,hm]
  rw [cell_absent p (by rw [hz,zero_mul]),hz]; simp [evalQ]

theorem eval_matrix (hp : p.ready) (hv : HasColor p.color v) (w : Mask4) :
    evalQ (p.matrix w) (p.restrict v) = bilinear w v := by
  rw [matrix,evalQ_list,bilinear,eq_mask hv.1]
  apply congrArg List.sum
  refine List.map_congr_left fun m hm => ?_
  rw [eval_cell,←bits_act,pull_eq hp hv hm,pull_eq hp hv (act_mem w hm)]

theorem form_block (hp : p.ready) (hv : HasColor p.color v) (L : Hamilton) :
    evalQ (p.block L) (p.restrict v) = form L v := by
  simp only [block,evalQ_list,evalQ_smul,eval_matrix hp hv,form]

theorem to_color (hp : p.ready) {L : Hamilton} (h : ∀ z, 0 ≤ evalQ (p.block L) z) :
    AtColor L p.color := by
  intro v hv
  exact (form_block hp hv L) ▸ h (p.restrict v)

end Route
end Bilayer.Block.Twelve
