module

public import Bilayer.Taper.Correlations

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Signal.Signed
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-- The second projection is the sublattice bit, in the signed coordinate
system. Equal-colour correlations are nonnegative. Four-site products need
a distinctness check for the lower bound −3. -/
def low (j : ℕ) : ℤ :=
  if j%2 = 1 then if (addrRead (j/2)).2 then -3 else 0
  else
    let p := (j/2-1).unpair
    if sites (addrRead p.1) (addrRead p.2.unpair.1) (addrRead p.2.unpair.2) then -3 else -9

def high (j : ℕ) : ℤ :=
  if j%2 = 1 then
    let x := addrRead (j/2)
    if x.2 then 0 else if small x then 1 else 3
  else 9

variable {u : Wave (box n g)} {j : ℕ}

theorem low_ok (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hj : j ≠ 0) : (low j:ℝ) ≤ obs u j := by
  have h := (abs_le.mp (obs_abs hu.1 j)).1
  by_cases h₁ : j%2 = 1
  · simp only [low,rangeOf,obs,ite_eq_right hj,ite_eq_left h₁] at h ⊢
    cases e : (addrRead (j/2)).2
    · simpa using sign_lower hg hu e
    simpa using h
  simp only [low,rangeOf,obs,ite_eq_right hj,ite_eq_right h₁] at h ⊢
  split
  next hs => simpa using four_lower hn hu.1 hs
  next => simpa using h

theorem high_ok (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hj : j ≠ 0) : obs u j ≤ (high j:ℝ) := by
  have h := (abs_le.mp (obs_abs hu.1 j)).2
  by_cases h₁ : j%2 = 1
  · simp only [high,rangeOf,obs,ite_eq_right hj,ite_eq_left h₁] at h ⊢
    split
    next he => simpa using sign_upper hg hu he
    split
    next hs => simpa using pair_upper hn hu.1 hs
    next => exact h
  simpa only [high,rangeOf,ite_eq_right h₁] using h

def least (t : Term) : ℤ :=
  if t.1 = 0 then t.2.2
  else if 0 ≤ t.2.2 then low t.1 * t.2.2 else high t.1 * t.2.2

def enough (L : Lin) : Bool :=
  let s := Lin.compact L
  (s.all fun t => decide (t.2.1 = 0)) && decide (0 ≤ (s.map least).sum)

theorem least_ok (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (t : Term) (ht : t.2.1 = 0) :
    (least t:ℝ) ≤ obs u t.1*g^t.2.1*t.2.2 := by
  rw [least,ht,pow_zero,mul_one]
  split
  next h => rw [h,obs_unit,one_mul]
  next h =>
    split
    next hp =>
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonneg_right (low_ok hn hg hu h) (by exact_mod_cast hp)
    next hp =>
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonpos_right (high_ok hn hg hu h) (by exact_mod_cast le_of_not_ge hp)

theorem least_total (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {L : Lin} (h : L.all fun t => decide (t.2.1 = 0)) :
    ((L.map least).sum : ℝ) ≤ Lin.val u L := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.sum_cons,Int.cast_add,Lin.val_cons]
    exact add_le_add (least_ok hn hg hu t h.1) (ih h.2)

theorem enough_ok (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {L : Lin} (h : enough L) : 0 ≤ Lin.val u L := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← Lin.val_compact]
  exact le_trans (by exact_mod_cast h.2) (least_total hn hg hu h.1)

end Bilayer.Signal.Signed
