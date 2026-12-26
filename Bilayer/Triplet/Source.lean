module

public import Bilayer.Triplet.Bills

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-! # Geometry of the first-order term

For L≥4 a given unordered pair is contributed by at most one edge.
Each rung meets two outgoing and two incoming edges. -/

variable {z u : ℝ}

def source (z u : ℝ) (n : ℕ) := ∑ i : Rung n, ∑ a : Bool,
  deposit z u i (i+lattice n a)

theorem deposit_hit (hz : 0 < z) (u : ℝ) (i : Rung n) (a : Bool) (l : Rung n) :
    hit l (deposit z u i (i+lattice n a)) =
      if l = i ∨ l = i+lattice n a then deposit z u i (i+lattice n a) else 0 := by
  simp only [deposit,map_smul,hit_seed hz (site_ne i a),smul_ite,smul_zero]

theorem deposit_exact (hz : 0 < z) (hu : 0 ≤ u) (i : Rung n) (a : Bool) :
    total (deposit z u i (i+lattice n a)) = stake z u := by
  have h := site_ne i a
  obtain ⟨hi,hj,_⟩ := seed_bounds hz h
  have hf : Filled i (deposit z u i (i+lattice n a)) := by rw [Filled,deposit,map_smul,hi]
  have hg : Filled (i+lattice n a) (deposit z u i (i+lattice n a)) := by rw [Filled,deposit,map_smul,hj]
  have hm := (pair_double hz h hf hg).2.2.1
  have hc : 0 ≤ credit u := by unfold credit; positivity
  rw [deposit_down hz u h,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,
    total_one,mul_one,credit] at hm
  have h' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*z^2)
  rw [← mul_assoc,mul_one_div_cancel (by positivity),one_mul] at h'
  exact le_antisymm (deposit_le hz hu h) ((show stake z u = 2*z^2*(3*u/8) by unfold stake; ring).trans_le h')

theorem source_local (hz : 0 < z) (u : ℝ) (i : Rung n) :
    hit i (source z u n) = ∑ a : Bool,
      (deposit z u i (i+lattice n a) + deposit z u (i-lattice n a) i) := by
  unfold source
  rw [sum_comm,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum, ← add_sum_erase _ _ (mem_univ i)]
  rw [deposit_hit hz,ite_eq_left (Or.inl rfl)]
  congr 1
  have h : i-lattice n a ≠ i := by
    intro h
    exact site_ne i a (by simpa only [h] using (sub_add_cancel i (lattice n a)).symm)
  rw [sum_eq_single_of_mem (i-lattice n a) (mem_erase.mpr ⟨h,mem_univ _⟩)]
  · rw [deposit_hit hz,sub_add_cancel,ite_eq_left (Or.inr rfl)]
  intro l hl hl'
  rw [deposit_hit hz,ite_eq_right]
  rintro (rfl|h')
  · exact (mem_erase.mp hl).1 rfl
  · exact hl' (eq_sub_iff_add_eq.mpr h'.symm)

theorem source_mass (hz : 0 < z) (hu : 0 ≤ u) (i : Rung n) :
    total (hit i (source z u n)) ≤ 4 * stake z u := by
  have hv (a : Bool) :
      total (deposit z u i (i+lattice n a) + deposit z u (i-lattice n a) i) ≤
        2 * stake z u := by
    have h := deposit_exact hz hu (i-lattice n a) a
    rw [sub_add_cancel] at h
    exact (total_add _ _).trans_eq (by rw [deposit_exact hz hu,h,two_mul])
  rw [source_local hz,Fintype.sum_bool]
  exact (total_add _ _).trans ((add_le_add (hv _) (hv _)).trans_eq (by ring))

theorem source_joint (hz : 0 < z) (u : ℝ) (hn : 0 < n) (i : Rung n) (a : Bool) :
    hit (i+lattice n a) (hit i (source z u n)) = deposit z u i (i+lattice n a) := by
  have hs (l : Rung n) (d : Bool) :
      hit (i+lattice n a) (hit i (deposit z u l (l+lattice n d))) =
        if i = l ∧ a = d then deposit z u l (l+lattice n d) else 0 := by
    rw [deposit_hit hz]
    split
    next h =>
      rw [deposit_hit hz]
      have he : (i+lattice n a = l ∨ i+lattice n a = l+lattice n d) ↔ i = l ∧ a = d := by
        constructor
        · intro h'
          apply edge_unique hn
          rcases h with h|h <;> rcases h' with h'|h'
          · exact (site_ne i a (h.trans h'.symm)).elim
          · exact Or.inl ⟨h,h'⟩
          · exact Or.inr ⟨h,h'⟩
          · exact (site_ne i a (h.trans h'.symm)).elim
        rintro ⟨rfl,rfl⟩
        exact Or.inr rfl
      simp only [he]
    next h =>
      rw [map_zero,ite_eq_right (fun hh => h (Or.inl hh.1))]
  simp only [source,map_sum,hs,ite_and]
  simp

theorem source_number (hz : 0 < z) (u : ℝ) (n : ℕ) :
    number (source z u n) = (u:ℂ) • ∑ i : Rung n, ∑ a : Bool, seed z i (i+lattice n a) := by
  rw [source,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [number_eq,← add_sum_erase _ _ (mem_univ i),deposit_hit hz,ite_eq_left (Or.inl rfl)]
  rw [sum_eq_single_of_mem (i+lattice n a) (mem_erase.mpr ⟨(site_ne i a).symm,mem_univ _⟩)]
  · rw [deposit_hit hz,ite_eq_left (Or.inr rfl),deposit,← add_smul]
    congr 1; push_cast; ring
  intro j hj h
  rw [deposit_hit hz,ite_eq_right (not_or.mpr ⟨(mem_erase.mp hj).1,h⟩)]

theorem source_pull (hz : 0 < z) (u : ℝ) (l : Rung n) :
    pull (Equiv.addLeft l) (source z u n) = source z u n := by
  rw [source,map_sum]
  refine Fintype.sum_equiv (Equiv.addLeft l) _ _ fun i => ?_
  simp only [map_sum,deposit,map_smul,seed_pull hz (site_ne _ _),Equiv.coe_addLeft,add_assoc]

end Bilayer.Triplet
