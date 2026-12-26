module

public import Bilayer.Cluster.Star

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Joint estimate of the two hopping terms -/

variable {i j : R} {x y : Poly R} {M N : Finset R}

theorem slice_clear_other (h : i ≠ j) (hj : Clear j x) (a : Color) :
    Clear j (slice i a x) := by
  unfold Clear
  ext k
  by_cases he : k j = 0
  · simp [hit_apply,he]
  have he' : x (update k i a) = 0 := by
    by_contra hn
    simpa [h.symm,he] using hj.coeff hn
  simp [slice_apply,hit_apply,he']

theorem pull_clear (h : i ≠ j) (hi : Clear i x) (hj : Clear j x) :
    pull (Equiv.swap i j) x = x := by
  refine map_basis (W := pull (Equiv.swap i j)) (U := 1) x fun k hk => ?_
  rw [trade_ket h,hi.coeff hk,hj.coeff hk]
  change ket _ = ket k
  congr 1
  funext l
  by_cases hl : l = i
  · simp [hl,writePair,hi.coeff hk]
  by_cases hl' : l = j
  · simp [hl',writePair,hj.coeff hk]
  simp [hl,hl',writePair]

theorem trade_tile (h : i ≠ j) (a : Color) :
    pull (Equiv.swap i j) (tile i a) = tile j a := by
  rw [tile,tile,trade_ket h]
  congr 1
  funext l
  by_cases hl : l = i
  · simp [hl,writePair,point,h,h.symm]
  by_cases hl' : l = j
  · simp [hl',writePair,point,h.symm]
  simp [hl,hl',point,writePair]

theorem trade_frame (h : i ≠ j) (hi : Filled i x) (hj : Clear j x) :
    pull (Equiv.swap i j) x = frame j (fun a => slice i a x) := by
  conv_lhs => rw [← show hit i x = x from hi,hit_tiles,map_sum]
  exact sum_congr rfl fun a _ => by
    rw [pull_mul,trade_tile h,pull_clear h (clear_slice _ _ _) (slice_clear_other h hj _)]

theorem join_frame (h : i ≠ j) (hi : Filled i x) (hi' : Filled i y) (hj' : Clear j y) :
    x * pull (Equiv.swap i j) y =
      frame i (fun a => frame j (fun b => slice i a x * slice i b y)) := by
  rw [trade_frame h hi' hj']
  conv_lhs => arg 1; rw [← show hit i x = x from hi,hit_tiles]
  rw [sum_mul]
  conv_rhs => rw [frame]
  refine sum_congr rfl fun a _ => ?_
  rw [frame,frame,mul_sum,mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem form_trade (h : i ≠ j) (hi : Filled i x) (hj : Clear j x)
    (hi' : Filled i y) (hj' : Clear j y) :
    form (x * pull (Equiv.swap i j) y) (y * pull (Equiv.swap i j) x) =
      ∑ a ∈ colors, ∑ b ∈ colors,
        form (slice i a x * slice i b y) (slice i a y * slice i b x) := by
  rw [join_frame h hi hi' hj',join_frame h hi' hi hj,form_frame]
  · exact sum_congr rfl fun a _ => form_frame _ _ _ fun b _ =>
      (slice_clear_other h hj' _).mul (slice_clear_other h hj _)
  intro a _
  unfold Clear frame
  rw [map_sum]
  exact sum_eq_zero fun b _ =>
    (clear_tile h b).mul ((clear_slice i a y).mul (clear_slice i b x))

omit [DecidableEq R] in
theorem lies_pull (hx : Lies M x) (e : Equiv.Perm R) :
    Lies (M.map e.toEmbedding) (pull e x) := by
  intro k hk
  have hm := hx _ (show x (changeKey e k) ≠ 0 from hk)
  rw [← hm]
  ext l; simp [key_at]

theorem lies_trade (h : i ≠ j) (hx : Lies M x) (hi : Filled i x)
    (hj : Clear j x) : Lies (insert j (M.erase i)) (pull (Equiv.swap i j) x) := by
  rw [trade_frame h hi hj,frame]
  refine Lies.sum _ _ fun a ha => ?_
  simpa using (lies_tile j (mem_colors.mp ha)).mul (lies_slice hx i a)

end Bilayer.Triplet.Cluster
