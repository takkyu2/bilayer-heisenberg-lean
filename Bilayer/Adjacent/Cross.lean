module

public import Bilayer.Paths.Profile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # Reserving five paths with a different neighbour omitted -/

def Compatible (z u v A B : ℝ) (C : BellVec n) : Prop :=
  Refined z u v A B C ∧ ∀ i, ∀ j ∈ links i, ∀ k ∈ links i,
    total (away k (hit i (C + source z u n) + part z v j i)) ≤ A - 5*stake z v

theorem Compatible.enlarge {a' b' : ℝ} (hc : Compatible z u v A B C)
    (ha : A ≤ a') (hb : B ≤ b') : Compatible z u v a' b' C :=
  ⟨hc.1.enlarge ha hb,fun i j hj k hk =>
    (hc.2 i j hj k hk).trans (sub_le_sub ha le_rfl)⟩

theorem Compatible.control (hc : Compatible z u v A B C)
    (hy : Profile Y r b) (ht : 0 ≤ t) :
    Compatible z u v (A+t*(r-b)) (B+t*b) (C+(t:ℂ) • Y) := by
  refine ⟨hc.1.control hy ht,?_⟩
  intro i j hj k hk
  have he : total (away k (hit i Y)) = r-b := by
    rw [← hy.2.1 i,total_split k (hit i Y),hy.2.2 i k hk,add_sub_cancel_right]
  rw [add_right_comm C,map_add (hit i),map_smul (hit i),
    add_right_comm _ _ (part z v j i),map_add (away k),map_smul]
  refine (total_add _ _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,he]
  linarith only [hc.2 i j hj k hk]

theorem Compatible.terminal (hc : Compatible z u v A B C) (hy : Profile Y r b) :
    Compatible z u v (A+(r-b)) (B+b) (C+Y) := by
  simpa only [one_mul,Complex.ofReal_one,one_smul] using hc.control hy (show (0:ℝ) ≤ 1 by norm_num)

theorem third_site (hd : 2 ≤ degree (insert j M) i) (hj : j ∈ links i) :
    ∃ k ∈ links i, k ∈ (M.erase i).erase j := by
  have hc : 0 < ((links i ∩ insert j M).erase j).card := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨hj,mem_insert_self _ _⟩)]
    unfold degree at hd
    omega
  obtain ⟨k,hk⟩ := card_pos.mp hc
  obtain ⟨hkj,hs⟩ := mem_erase.mp hk
  obtain ⟨hk,hm⟩ := mem_inter.mp hs
  exact ⟨k,hk,mem_erase.mpr ⟨hkj,mem_erase.mpr
    ⟨(link_ne hk).symm,(mem_insert.mp hm).resolve_left hkj⟩⟩⟩

theorem prune_skip {R : Type} [Fintype R] [DecidableEq R] {k : R} {S : Finset R}
    (hk : k ∈ S) (x : Poly R) : total (prune S x) ≤ total (away k x) := by
  have h : prune S (away k x) = prune S x := by
    rw [prune_away,← prune_insert,insert_eq_of_mem hk]
  exact h ▸ prune_total S (away k x)

end Bilayer.Triplet.Cluster.Adjacent
