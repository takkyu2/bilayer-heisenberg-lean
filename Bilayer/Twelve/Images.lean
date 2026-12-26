module

public import Bilayer.Twelve.Packed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Exact packed action on a signed orbit space -/

theorem balanced_length : balanced.length = 924 := by
  set_option maxRecDepth 30000 in
  set_option maxHeartbeats 12000000 in decide +kernel

variable {r : ℕ} {α : Type}

theorem small_list (L : List α) (F : α → Table r) (bound : α → ℤ)
    (h : ∀ i, Small (F i) (bound i)) : Small (L.map F).sum (L.map bound).sum := by
  induction L with
  | nil => intro i j; simp
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    intro i j
    rw [Pi.add_apply,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (h t i j) (ih i j))

namespace Route

def pixel (p : Route) (m k : ℕ) :=
  if p.coeff m * p.coeff k = 0 then 0 else
  singleDigit (p.coeff m * p.coeff k) (p.size*p.index m + p.index k)

def image (p : Route) (w : Mask4) :=
  (balanced.map fun m => p.pixel m (act w m)).sum

theorem pack_cell (p : Route) (m k : ℕ) : pack (p.cell m k) = p.pixel m k := by
  have he : p.pixel m k = p.coeff m * p.coeff k * digitBase ^ (p.size*p.index m + p.index k) := by
    rw [pixel,singleDigit_eq]
    split <;> simp_all only [zero_mul]
  rw [he]
  by_cases hm : p.index m < p.size
  · by_cases hk : p.index k < p.size
    · let i : Fin p.size := ⟨_,hm⟩
      let j : Fin p.size := ⟨_,hk⟩
      have hi (a : Fin p.size) : p.index m = a.val ↔ i=a := (Fin.ext_iff (a:=i) (b:=a)).symm
      have hj (b : Fin p.size) : p.index k = b.val ↔ j=b := (Fin.ext_iff (a:=j) (b:=b)).symm
      simp [pack,cell,hi,hj,ite_and,ite_mul]
      exact Or.inl rfl
    have hz : p.coeff k = 0 := by simp [coeff,hk]
    simp [pack,cell,hz]
  have hz : p.coeff m = 0 := by simp [coeff,hm]
  simp [pack,cell,hz]

theorem pack_matrix (p : Route) (w : Mask4) : pack (p.matrix w) = p.image w := by
  simp only [matrix,pack_list,pack_cell,image]

theorem small_cell (p : Route) (m k : ℕ) : Small (p.cell m k) 1 := by
  intro i j
  rw [cell]
  split
  · rw [abs_mul]
    exact (mul_le_mul (coeff_le p m) (coeff_le p k) (by positivity) (by positivity)).trans
      (by norm_num)
  simp

theorem small_matrix (p : Route) (w : Mask4) : Small (p.matrix w) 924 := by
  have h := small_list balanced (fun m => p.cell m (act w m)) (fun _ => 1)
    (fun m => p.small_cell m _)
  rw [List.map_const',List.sum_replicate,balanced_length,nsmul_eq_mul,mul_one] at h
  exact h

def cost (L : Hamilton) : ℤ := 924 * (L.map fun t => |t.1|).sum

theorem small_block (p : Route) (L : Hamilton) : Small (p.block L) (cost L) := by
  simp only [block,cost,←List.sum_map_mul_left]
  apply small_list
  rintro ⟨a,w⟩ i j
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  rw [mul_comm 924]
  exact mul_le_mul_of_nonneg_left (small_matrix p w _ _) (abs_nonneg _)

theorem pack_block (p : Route) (L : Hamilton) :
    pack (p.block L) = (L.map fun t => t.1 * p.image t.2).sum := by
  simp only [block,pack_list,pack_mul,pack_matrix]

end Route
end Bilayer.Block.Twelve
