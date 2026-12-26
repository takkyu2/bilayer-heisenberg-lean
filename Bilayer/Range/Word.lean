module

public import Bilayer.Range.Motion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Updating the two masks -/

theorem shifted_X (c : Chart P) (x y : ℕ) (k : Config P) (i : Pin) :
    shifted c x y (toggle (c i) k) = shifted c (x ^^^ bit i) y k := by
  funext s
  by_cases hs : ∃ j, c j = s
  · obtain ⟨j,rfl⟩ := hs
    rw [shifted_at,shifted_at,Nat.testBit_xor,bit_test]
    by_cases h : j = i
    · simp [h,toggle]
    simp [toggle,h,Ne.symm h]
  rw [shifted_off _ _ _ _ _ hs,shifted_off _ _ _ _ _ hs]
  simp [toggle,show s ≠ c i from fun h => hs ⟨_,h.symm⟩]

theorem shifted_T (c : Chart P) (x y : ℕ) (k : Config P) (i : Pin) :
    shifted c x y (stepT (c i) k) = shifted c x (y ^^^ bit i) k := by
  funext s
  by_cases hs : ∃ j, c j = s
  · obtain ⟨j,rfl⟩ := hs
    rw [shifted_at,shifted_at,Nat.testBit_xor,bit_test]
    by_cases h : j = i
    · subst j
      cases hc : (c i).2 <;> simp [stepT,hc,toggle]
    unfold stepT
    split <;> simp [toggle,h,Ne.symm h]
  rw [shifted_off _ _ _ _ _ hs,shifted_off _ _ _ _ _ hs]
  unfold stepT
  split <;> simp [toggle,show s ≠ c i from fun h => hs ⟨_,h.symm⟩]

def piece (c : Chart P) (y : ℕ) (k : Config P) (i : Pin) : ℂ :=
  if y.testBit i.val then phase (c i).2 * pm (k (c i)) else 1

theorem charge_at (c : Chart P) (y : ℕ) (k : Config P) (i : Pin) :
    charge c y k = piece c y k i * ∏ j ∈ univ.erase i, piece c y k j :=
  (mul_prod_erase _ (piece c y k) (mem_univ i)).symm

theorem charge_X (c : Chart P) (y : ℕ) (k : Config P) (i : Pin) :
    (spin (c i).2:ℂ) * charge c y (toggle (c i) k) =
      (spin (paint c y (c i)):ℂ) * charge c y k := by
  rw [charge_at _ _ _ i,charge_at _ _ k i,← mul_assoc,← mul_assoc]
  congr 1
  · rw [paint_at]
    cases h : (c i).2 <;> cases hy : y.testBit i.val <;> cases hk : k (c i) <;>
      simp [piece,pm,toggle,h,hy,hk,spin]
  exact prod_congr rfl fun j hj => by simp [piece,toggle,(mem_erase.mp hj).1]

theorem charge_T (c : Chart P) (y : ℕ) (k : Config P) (i : Pin) :
    phase (c i).2 * pm (k (c i)) * charge c y (stepT (c i) k) =
      charge c (y ^^^ bit i) k := by
  rw [charge_at _ _ _ i,charge_at _ _ k i,← mul_assoc]
  congr 1
  · cases h : (c i).2 <;> cases hy : y.testBit i.val <;> cases hk : k (c i) <;>
      simp [piece,pm,phase,stepT,toggle,h,hy,hk,Nat.testBit_xor,bit_test]
  refine prod_congr rfl fun j hj => ?_
  have h := (mem_erase.mp hj).1
  unfold stepT
  split <;> simp [piece,toggle,h,Ne.symm h,Nat.testBit_xor,bit_test]

theorem motion_one (c : Chart P) : Motion c 0 0 1 1 := by
  intro k
  have e : shifted c 0 0 k = k := by
    funext i
    unfold shifted
    split <;> simp
  simp [e,charge]

theorem Motion.T_step (h : Motion c x y r A) (i : Pin) :
    Motion c x (y ^^^ bit i) r (A * T (c i)) := by
  intro k
  rw [mul_apply_eq_comp,plane_T,map_smul,h,smul_smul,shifted_T,← charge_T]
  congr 1
  ring

theorem Motion.X_step (h : Motion c x y r A) (i : Pin) :
    Motion c (x ^^^ bit i) y (r * spin (paint c y (c i))) (A * X (c i)) := by
  intro k
  rw [mul_apply_eq_comp,plane_X,map_smul,h,smul_smul,shifted_X,Complex.ofReal_mul,
    mul_left_comm,charge_X,mul_assoc]

theorem Motion.scale (h : Motion c x y r A) (q : ℝ) :
    Motion c x y (q*r) ((q : ℂ) • A) := by
  intro k
  rw [LinearMap.smul_apply,h,smul_smul,Complex.ofReal_mul,mul_assoc]

end Bilayer.Range
