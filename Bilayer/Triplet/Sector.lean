module

public import Bilayer.Triplet.Bell

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Occupancy sectors at two specified rungs -/

def Filled (i : R) (x : Poly R) := hit i x = x
def Clear (i : R) (x : Poly R) := hit i x = 0

variable {i j : R} {x y : Poly R}

theorem filled_hit (i : R) (x : Poly R) : Filled i (hit i x) := hit_twice _ _
theorem clear_away (i : R) (x : Poly R) : Clear i (away i x) := hit_away _ _
theorem filled_activity (i : R) (x : Poly R) : Filled i (activity i x) := hit_activity _ _
theorem clear_one (i : R) : Clear i (1 : Poly R) := hit_one i

theorem Filled.mul_zero (h : Filled i x) (h' : Filled i y) : x*y = 0 := by
  unfold Filled at *
  simpa only [h,h'] using hit_annihilate i x y

theorem Filled.mul (h : Filled i x) (y : Poly R) : Filled i (x*y) := by
  unfold Filled at *
  rw [hit_mul, h]
  have he : x * hit i y = 0 := by simpa only [h] using hit_annihilate i x y
  rw [he,add_zero]

theorem Filled.mul_right (h : Filled i x) (y : Poly R) : Filled i (y*x) := mul_comm x y ▸ (h.mul y)

theorem Filled.add (h : Filled i x) (h' : Filled i y) : Filled i (x+y) := by
  unfold Filled at *
  rw [map_add,h,h']

theorem Filled.sub (h : Filled i x) (h' : Filled i y) : Filled i (x-y) := by
  unfold Filled at *
  rw [map_sub,h,h']

theorem Clear.mul (h : Clear i x) (h' : Clear i y) : Clear i (x*y) := by
  unfold Clear at *
  rw [hit_mul, h, h',zero_mul,mul_zero,add_zero]

theorem Filled.hit' (h : Filled i x) (j : R) : Filled i (hit j x) := by
  unfold Filled at *
  rw [hit_comm,h]

theorem Clear.hit' (h : Clear i x) (j : R) : Clear i (hit j x) := by
  unfold Clear at *
  rw [hit_comm,h,map_zero]

theorem Filled.away' (h : Filled i x) (j : R) : Filled i (away j x) := by
  unfold Filled at *
  rw [hit_away_comm,h]

theorem Clear.away' (h : Clear i x) (j : R) : Clear i (away j x) := by
  unfold Clear at *
  rw [hit_away_comm,h,map_zero]

theorem Filled.coeff {k : Key R} (h : Filled i x) (hk : x k ≠ 0) : k i ≠ 0 := by
  by_contra hn
  apply hk
  have h' : hit i x = x := h
  rw [← h',hit_apply,ite_eq_right (by simpa using hn)]

theorem Clear.coeff {k : Key R} (h : Clear i x) (hk : x k ≠ 0) : k i = 0 := by
  by_contra hn
  have e : hit i x k = 0 := by rw [show hit i x = 0 from h]; rfl
  exact hk ((ite_eq_left (mem_occ.mpr hn)).symm.trans e)

theorem split_hit (i : R) (x : Poly R) : away i x + hit i x = x := by
  rw [away_eq, sub_add_cancel]

theorem restrict_sum {W : Op R} (x : Poly R) {b : ℝ}
    (h : ∀ k, x k ≠ 0 → total (W (ket k)) ≤ b) : total (W x) ≤ b * total x := by
  conv_lhs => rw [← expand x,map_sum]
  conv_rhs => unfold total; rw [mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases hx : x k = 0
  · simp [hx]
  rw [map_smul,total_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h k hx) (norm_nonneg _)

theorem map_basis {W U : Op R} (x : Poly R)
    (h : ∀ k, x k ≠ 0 → W (ket k) = U (ket k)) : W x = U x := by
  rw [← expand x,map_sum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hx : x k = 0
  · simp [hx]
  rw [map_smul,map_smul,h k hx]

theorem filled_map {W : Op R} (i : R) (x : Poly R)
    (h : ∀ k, x k ≠ 0 → Filled i (W (ket k))) : Filled i (W x) :=
  map_basis (W := hit i ∘ₗ W) (U := W) x h

theorem clear_map {W : Op R} (i : R) (x : Poly R)
    (h : ∀ k, x k ≠ 0 → Clear i (W (ket k))) : Clear i (W x) :=
  map_basis (W := hit i ∘ₗ W) (U := 0) x h

theorem double_hit_bound {W : Op R} {i j : R} {K : ℝ}
    (h₀ : ∀ y, Clear i y → Clear j y → W y = 0)
    (hi : ∀ y, Filled i y → Clear j y → total (W y) ≤ K * total y)
    (hj : ∀ y, Filled j y → Clear i y → total (W y) ≤ K * total y)
    (h₂ : ∀ y, Filled i y → Filled j y → total (W y) ≤ 2*K * total y)
    (y : Poly R) :
    total (W y) ≤ K * (total (hit i y) + total (hit j y)) := by
  let a := away j (hit i y)
  let b := hit j (away i y)
  let d := hit j (hit i y)
  have ha := hi a ((filled_hit i y).away' j) (clear_away j _)
  have hb := hj b (filled_hit j _) ((clear_away i y).hit' j)
  have hd := h₂ d ((filled_hit i y).hit' j) (filled_hit j _)
  have hz := h₀ (away j (away i y)) ((clear_away i y).away' j) (clear_away _ _)
  have he : W y = W b + (W a + W d) := by
    unfold a b d
    rw [← map_add (W) (away j _), split_hit]
    nth_rw 1 [← split_hit i y]
    rw [map_add]
    nth_rw 1 [← split_hit j (away i y)]
    rw [map_add,hz,zero_add]
  have he₁ : total (hit i y) = total a + total d := total_split j _
  have he₂ : total (hit j y) = total b + total d := by
    rw [total_split i,← hit_away_comm,hit_comm i j]
  rw [he,he₁,he₂]
  exact (total_add _ _).trans ((add_le_add hb ((total_add _ _).trans
    (add_le_add ha hd))).trans_eq (by ring))

end Bilayer.Triplet
