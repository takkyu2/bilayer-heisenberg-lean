module

public import Bilayer.Cluster.Contraction

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Transport of a support and of a pair of triplets -/

variable {a b : Color} {i j : R} {x y : Poly R} {M N : Finset R}

theorem amp_pull (e : Equiv.Perm R) (x : Poly R) : amp (pull e x) = amp x := by
  unfold amp
  congr 1
  exact Fintype.sum_equiv (changeKey e) _ _ fun _ => rfl

theorem slab_pull (e : Equiv.Perm R) (M : Finset R) (x : Poly R) :
    slab M (pull e x) = pull e (slab (M.map e.symm.toEmbedding) x) := by
  ext k
  have he : occ (changeKey e k) = (occ k).map e.symm.toEmbedding := by
    ext i; simp [key_at]
  simp [slab_apply,pull_apply,he]

theorem total_pull (e : Equiv.Perm R) (x : Poly R) : total (pull e x) = total x := by
  unfold total
  refine Fintype.sum_equiv (Equiv.finsetCongr e.symm) _ _ fun M => ?_
  rw [slab_pull,amp_pull]; rfl

theorem trade_ket (h : i ≠ j) (k : Key R) :
    pull (Equiv.swap i j) (ket k) = ket (writePair k i j (k j) (k i)) := by
  rw [pull_ket]
  congr 1
  funext l
  by_cases hl : l = i
  · simp [hl,key_at,writePair]
  by_cases hl' : l = j
  · simp [hl',h.symm,key_at,writePair]
  simp [key_at,writePair,hl,hl',Equiv.swap_apply_of_ne_of_ne hl hl']

theorem trace_ket (h : i ≠ j) (k : Key R) :
    tracePair i j (ket k) = if k i = k j ∧ k i ≠ 0 then
      (pol (k i) : ℂ) • ket (writePair k i j 0 0) else 0 := by
  rw [trace_eq]
  by_cases he : k i = k j ∧ k i ≠ 0
  · have he' : update (update k i 0) j 0 = writePair k i j 0 0 := by
      funext l
      by_cases hl : l = i <;> by_cases hl' : l = j <;> simp [writePair,hl,hl',h]
    rw [ite_eq_left he,sum_eq_single_of_mem (k i) (mem_colors.mpr he.2)]
    · simp [slice_ket,h.symm,he.1,he']
    intro c _ hc; simp [slice_ket,Ne.symm hc]
  rw [ite_eq_right he]
  refine sum_eq_zero fun c hc => ?_
  by_cases e : k i = c
  · have he' : k j ≠ c := fun e' => he ⟨e.trans e'.symm,e ▸ mem_colors.mp hc⟩
    simp [slice_ket,e,h.symm,he']
  simp [slice_ket,e]

theorem trace_trade (h : i ≠ j) (x : Poly R) :
    tracePair i j (pull (Equiv.swap i j) x) = tracePair i j x := by
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih]
  | scale c u ih => simp only [map_smul,ih]
  | basis k =>
    rw [trade_ket h,trace_ket h,trace_ket h]
    have he : writePair (writePair k i j (k j) (k i)) i j 0 0 = writePair k i j 0 0 := by
      funext l
      simp [writePair]; split_ifs <;> rfl
    rw [he]
    by_cases e : k i = k j
    · simp [writePair,h.symm,e]
    simp [writePair,h.symm,e,Ne.symm e]

theorem metric_ket (h : i ≠ j) (k : Key R) (hi : k i = 0) (hj : k j = 0) :
    metric i j * ket k =
      ∑ a ∈ colors, (pol a : ℂ) • ket (writePair k i j a a) := by
  rw [metric,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have hn := mem_colors.mp ha
  rw [smul_mul_assoc,mul_assoc,tile_ket j hn,ite_eq_left hj,tile_ket i hn,
    ite_eq_left (by rwa [update_of_ne h])]
  congr 2
  funext l
  by_cases hl : l = i <;> by_cases hl' : l = j <;> simp [writePair,hl,hl',h.symm]

end Bilayer.Triplet.Cluster
