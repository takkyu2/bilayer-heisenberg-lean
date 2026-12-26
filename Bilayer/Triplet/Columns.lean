module

public import Bilayer.Triplet.Dilation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Individual columns in the rescaled basis -/

variable {z : ℝ} {i j : R} {k : Key R}

def pairOp (z : ℝ) (i j : R) := adjusted z (edge i j)

theorem pair_local (hz : 0 < z) (i j : R) : OnPair i j (pairOp z i j) :=
  (edge_onPair _ _).adjust hz

def amplitude (z : ℝ) (a b : Color) : ℂ :=
  (2 : ℂ)⁻¹ * ((-pol a * pol b : ℤ) : ℂ) * factor z⁻¹ a ^ 2 * factor z b ^ 2

theorem norm_pol (a : Color) : ‖(pol a : ℂ)‖ = 1 := by
  unfold pol; split <;> simp

theorem norm_move (a b : Color) : ‖(moveSign a b : ℂ)‖ = 1 := by
  unfold moveSign; split <;> simp

theorem norm_amplitude (z : ℝ) (a b : Color) :
    ‖amplitude z a b‖ = 1/2 * (if a = 0 then 1 else (z^2)⁻¹) *
      (if b = 0 then 1 else z^2) := by
  unfold amplitude
  rw [norm_mul,norm_mul,norm_mul, norm_inv, Complex.norm_ofNat, Int.cast_mul, Int.cast_neg,
    norm_mul,norm_neg,norm_pol,norm_pol,norm_pow,norm_pow]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [ha,hb,factor,sq_abs,inv_pow,one_div]

theorem col_formula (hz : 0 < z) (h : i ≠ j) (k : Key R) :
    pairOp z i j (ket k) =
      ∑ a : Color, ∑ b : Color,
        ((2:ℂ)⁻¹ * (coupling (k i) (k j) a b : ℂ) *
          (factor z⁻¹ (k i) * factor z⁻¹ (k j)) * (factor z a * factor z b)) •
            ket (writePair k i j a b) := by
  rw [pairOp,adjusted_eq,tilt_ket,map_smul,edge_ket,edgeCol,map_smul,map_smul]
  simp only [map_sum,map_smul,smul_sum,tilt_ket,smul_smul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  rw [mul_assoc ((2:ℂ)⁻¹ * _), ← pair_ratio h hz]
  ring

theorem col_equal (hz : 0 < z) (h : i ≠ j) (he : k i = k j) :
    pairOp z i j (ket k) = ∑ a ∈ univ.erase (k i),
      amplitude z (k i) a • ket (writePair k i j a a) := by
  rw [col_formula hz h]
  have hz' : (∑ b : Color,
    ((2:ℂ)⁻¹ * (coupling (k i) (k j) (k i) b : ℂ) *
      (factor z⁻¹ (k i) * factor z⁻¹ (k j)) * (factor z (k i) * factor z b)) •
      ket (writePair k i j (k i) b)) = 0 := by simp [coupling,← he]
  rw [← add_sum_erase _ _ (mem_univ (k i)),hz',zero_add]
  refine sum_congr rfl fun a ha => ?_
  have hn := (mem_erase.mp ha).1
  rw [sum_eq_single a]
  · simp only [coupling, ← he, ne_eq,Ne.symm hn,not_false_eq_true, and_self, ↓reduceIte, amplitude,sq]
  · intro b _ hb; simp [coupling,← he, Ne.symm hb]
  · simp

theorem col_distinct (hz : 0 < z) (h : i ≠ j) (he : k i ≠ k j) :
    pairOp z i j (ket k) =
      ((2:ℂ)⁻¹ * (moveSign (k i) (k j) : ℂ)) • ket (writePair k i j (k j) (k i)) := by
  rw [col_formula hz h, sum_eq_single (k j)]
  · rw [sum_eq_single (k i)]
    · simp only [coupling,he, and_self, ↓reduceIte]
      congr 1
      rw [mul_assoc _ (_ * _) (_ * _), mul_comm (factor z (k j)), mul_mul_mul_comm
        (factor z⁻¹ (k i)),factor_inv hz, factor_inv hz, one_mul, mul_one]
    · intro b _ hb
      simp [coupling,he,hb]
    · simp
  · intro a _ ha
    simp [coupling,he,ha]
  · simp

theorem norm_distinct (hz : 0 < z) (h : i ≠ j) (he : k i ≠ k j) :
    total (pairOp z i j (ket k)) = 1/2 := by
  rw [col_distinct hz h he,total_smul,norm_mul,norm_inv,Complex.norm_ofNat,
    norm_move,total_ket]; ring

theorem hit_write_left (k : Key R) (i j : R) (a b : Color) :
    hit i (ket (writePair k i j a b)) =
      if a = 0 then 0 else ket (writePair k i j a b) := by
  rw [hit_ket]
  simp [writePair]

theorem hit_write_right (h : i ≠ j) (k : Key R) (a b : Color) :
    hit j (ket (writePair k i j a b)) =
      if b = 0 then 0 else ket (writePair k i j a b) := by
  rw [hit_ket]
  simp [writePair,h.symm]

theorem col_empty (hz : 0 < z) (h : i ≠ j) (hi : k i = 0) (hj : k j = 0) :
    Filled i (pairOp z i j (ket k)) ∧ Filled j (pairOp z i j (ket k)) ∧
      total (pairOp z i j (ket k)) ≤ 3/2 * z^2 := by
  rw [col_equal hz h (hi.trans hj.symm),hi]
  refine ⟨?_,?_,?_⟩
  · unfold Filled
    rw [map_sum]
    exact sum_congr rfl fun a ha => by rw [map_smul,hit_write_left,ite_eq_right (mem_erase.mp ha).1]
  · unfold Filled
    rw [map_sum]
    exact sum_congr rfl fun a ha => by rw [map_smul,hit_write_right h,ite_eq_right (mem_erase.mp ha).1]
  · apply (total_sum _ _).trans
    calc
      _ = ∑ _a ∈ (univ : Finset Color).erase 0, (1/2 : ℝ) * z^2 := by
        exact sum_congr rfl fun a ha => by
          rw [total_smul,total_ket,norm_amplitude,ite_eq_left rfl,
            ite_eq_right (mem_erase.mp ha).1,mul_one,mul_one]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
        norm_num [Color]; exact le_of_eq (by ring)

theorem col_singleL (hz : 0 < z) (h : i ≠ j) (hi : k i ≠ 0) (hj : k j = 0) :
    Clear i (pairOp z i j (ket k)) ∧ Filled j (pairOp z i j (ket k)) ∧
      total (pairOp z i j (ket k)) ≤ 1/2 := by
  have he : k i ≠ k j := hj.symm ▸ hi
  refine ⟨?_,?_,(norm_distinct hz h he).le⟩
  · rw [Clear,col_distinct hz h he,map_smul,hit_write_left,ite_eq_left hj,smul_zero]
  · rw [Filled,col_distinct hz h he,map_smul,hit_write_right h,ite_eq_right hi]

theorem col_singleR (hz : 0 < z) (h : i ≠ j) (hi : k i = 0) (hj : k j ≠ 0) :
    Filled i (pairOp z i j (ket k)) ∧ Clear j (pairOp z i j (ket k)) ∧
      total (pairOp z i j (ket k)) ≤ 1/2 := by
  have he : k i ≠ k j := fun e => hj (e.symm.trans hi)
  refine ⟨?_,?_,(norm_distinct hz h he).le⟩
  · rw [Filled,col_distinct hz h he,map_smul,hit_write_left,ite_eq_right hj]
  · rw [Clear,col_distinct hz h he,map_smul,hit_write_right h,ite_eq_left hi,smul_zero]

theorem col_double (hz : 0 < z) (h : i ≠ j) (hi : k i ≠ 0) (hj : k j ≠ 0) :
    let v := pairOp z i j (ket k)
    hit i v = hit j v ∧ total (away i v) ≤ 1/(2*z^2) ∧ total (hit i v) ≤ 1 := by
  by_cases he : k i = k j
  · dsimp only
    rw [col_equal hz h he, ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩)]
    let v := amplitude z (k i) 0 • ket (writePair k i j 0 0)
    let w := ∑ a ∈ (univ.erase (k i)).erase 0,
      amplitude z (k i) a • ket (writePair k i j a a)
    have hi' : hit i (v+w) = w := by
      rw [map_add,show hit i v = 0 by
        unfold v; rw [map_smul,hit_write_left,ite_eq_left rfl,smul_zero], zero_add]
      unfold w
      rw [map_sum]
      exact sum_congr rfl fun a ha => by
        rw [map_smul, hit_write_left, ite_eq_right (mem_erase.mp ha).1]
    have hj' : hit j (v+w) = w := by
      rw [map_add,show hit j v = 0 by
        unfold v; rw [map_smul,hit_write_right h,ite_eq_left rfl,smul_zero], zero_add]
      unfold w
      rw [map_sum]
      exact sum_congr rfl fun a ha => by
        rw [map_smul, hit_write_right h, ite_eq_right (mem_erase.mp ha).1]
    refine ⟨hi'.trans hj'.symm,?_,?_⟩
    · change total (away i (v+w)) ≤ _
      rw [away_eq,hi',add_sub_cancel_right]
      unfold v
      rw [total_smul, norm_amplitude, total_ket,ite_eq_right hi,ite_eq_left rfl]
      exact le_of_eq (by ring)
    · change total (hit i (v+w)) ≤ _
      rw [hi']
      refine (total_sum _ _).trans ?_
      calc
        _ = ∑ _a ∈ (univ.erase (k i)).erase 0, (1/2:ℝ) := by
          refine sum_congr rfl fun a ha => ?_
          rw [total_smul,total_ket,norm_amplitude,ite_eq_right hi,
            ite_eq_right (mem_erase.mp ha).1,mul_one,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩),
            card_erase_of_mem (mem_univ _),card_univ]
          norm_num [Color]
  · let v := pairOp z i j (ket k)
    have hi' : hit i v = v := by
      unfold v; rw [col_distinct hz h he,map_smul,hit_write_left,ite_eq_right hj]
    have hj' : hit j v = v := by
      unfold v; rw [col_distinct hz h he,map_smul,hit_write_right h,ite_eq_right hi]
    refine ⟨hi'.trans hj'.symm,?_,?_⟩
    · change total (away i v) ≤ _
      rw [away_eq,hi',sub_self,total_zero]; positivity
    · change total (hit i v) ≤ _
      rw [hi',norm_distinct hz h he]; norm_num

variable {x : Poly R}

theorem pair_empty (hz : 0 < z) (h : i ≠ j) (hi : Clear i x) (hj : Clear j x) :
    Filled i (pairOp z i j x) ∧ Filled j (pairOp z i j x) ∧
      total (pairOp z i j x) ≤ 3/2 * z^2 * total x := by
  have he (k : Key R) (hk : x k ≠ 0) := col_empty hz h (hi.coeff hk) (hj.coeff hk)
  exact ⟨filled_map _ _ (fun k hk => (he k hk).1),filled_map _ _ (fun k hk => (he k hk).2.1),
    restrict_sum _ fun k hk => (he k hk).2.2⟩

theorem pair_singleL (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x) :
    Clear i (pairOp z i j x) ∧ Filled j (pairOp z i j x) ∧
      total (pairOp z i j x) ≤ 1/2 * total x := by
  have he (k : Key R) (hk : x k ≠ 0) := col_singleL hz h (hi.coeff hk) (hj.coeff hk)
  exact ⟨clear_map _ _ (fun k hk => (he k hk).1),filled_map _ _ (fun k hk => (he k hk).2.1),
    restrict_sum _ fun k hk => (he k hk).2.2⟩

theorem pair_singleR (hz : 0 < z) (h : i ≠ j) (hi : Clear i x) (hj : Filled j x) :
    Filled i (pairOp z i j x) ∧ Clear j (pairOp z i j x) ∧
      total (pairOp z i j x) ≤ 1/2 * total x := by
  have he (k : Key R) (hk : x k ≠ 0) := col_singleR hz h (hi.coeff hk) (hj.coeff hk)
  exact ⟨filled_map _ _ (fun k hk => (he k hk).1),clear_map _ _ (fun k hk => (he k hk).2.1),
    restrict_sum _ fun k hk => (he k hk).2.2⟩

theorem pair_double (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    let v := pairOp z i j x
    Filled j (hit i v) ∧ Clear j (away i v) ∧
      total (away i v) ≤ 1/(2*z^2) * total x ∧ total (hit i v) ≤ total x := by
  have he (k : Key R) (hk : x k ≠ 0) := col_double hz h (hi.coeff hk) (hj.coeff hk)
  have heq : hit i (pairOp z i j x) = hit j (pairOp z i j x) :=
    map_basis (W := hit i ∘ₗ pairOp z i j) (U := hit j ∘ₗ pairOp z i j) _
      fun k hk => (he k hk).1
  dsimp only
  refine ⟨by rw [heq]; exact filled_hit j _, ?_,
    restrict_sum (W := away i ∘ₗ pairOp z i j) _ fun k hk => (he k hk).2.1,?_⟩
  · rw [away_eq,heq,← away_eq]
    exact clear_away _ _
  · exact (restrict_sum (W := hit i ∘ₗ pairOp z i j) _ (b := 1)
      (fun k hk => (he k hk).2.2)).trans_eq (one_mul _)

end Bilayer.Triplet
