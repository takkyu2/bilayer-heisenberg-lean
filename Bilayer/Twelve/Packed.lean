module

public import Bilayer.Twelve.Table
public import Bilayer.Cert.Digits

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Test a whole integer table with a signed-digit calculation -/

open Bilayer.Cert

variable {r : ℕ}

def lane := 112
def digitBase : ℤ := Cert.base (lane-1)
def serial {r : ℕ} (i j : Fin r) := r * i.val + j.val
def singleDigit (a : ℤ) (k : ℕ) := a * ((1 <<< (lane*k):ℕ):ℤ)

theorem singleDigit_eq (a : ℤ) (k : ℕ) : singleDigit a k = a * digitBase^k := by
  simp only [singleDigit,Nat.shiftLeft_eq,one_mul,pow_mul,digitBase,Cert.base]
  rw [Nat.cast_pow]
  rfl

def pack (M : Table r) : ℤ := ∑ i, ∑ j, M i j * digitBase ^ serial i j

def Small (M : Table r) (h : ℤ) := ∀ i j, |M i j| ≤ h

theorem pack_add (M N : Table r) : pack (M + N) = pack M + pack N := by
  simp [pack,add_mul,sum_add_distrib]

theorem pack_sub (M N : Table r) : pack (M - N) = pack M - pack N := by
  simp [pack,sub_mul,sum_sub_distrib]

theorem pack_mul (a : ℤ) (M : Table r) : pack (a • M) = a * pack M := by
  simp [pack,mul_sum,mul_assoc]

theorem pack_list {α : Type} (L : List α) (F : α → Table r) :
    pack (L.map F).sum = (L.map fun i => pack (F i)).sum := by
  induction L with
  | nil => simp [pack]
  | cons t l ih => rw [List.map_cons,List.sum_cons,pack_add,ih,List.map_cons,List.sum_cons]

theorem serial_lt (i j : Fin r) : serial i j < r*r :=
  calc
    _ < r*(i.val+1) := by rw [mul_add,mul_one]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ r*r := Nat.mul_le_mul_left _ i.isLt

theorem serial_inj {i j u v : Fin r} (h : serial i j = serial u v) : i = u ∧ j = v := by
  have increasing {a b c d : Fin r} (h : a < b) : serial a c < serial b d := calc
    _ < r*(a.val+1) := by rw [mul_add,mul_one]; exact Nat.add_lt_add_left c.isLt _
    _ ≤ r*b.val := Nat.mul_le_mul_left r h
    _ ≤ _ := Nat.le_add_right _ _
  rcases lt_trichotomy i u with l|l|l
  · exact ((increasing l).ne h).elim
  · subst u; exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩
  · exact ((increasing l).ne h.symm).elim

theorem read_one {I : Type} [Fintype I] {a : I → ℤ} {d : I → ℕ} {w m : ℕ}
    (ha : ∑ i, |a i| < ((2^w:ℕ):ℤ)) (hs : safe w m (evalInt a d (Cert.base w)))
    (i : I) (hi : d i < m) (hd : ∀ j, d j = d i → j ≠ i → a j = 0) :
    0 ≤ a i := by
  induction m generalizing d a with
  | zero => omega
  | succ m ih =>
    have hz : |Cert.zeroth a d| < ((2^w:ℕ):ℤ) := by
      refine lt_of_le_of_lt ?_ ha
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by split <;> simp)
    obtain ⟨h₀,h₁⟩ := safe_step hs hz (splitInt a d _)
    by_cases h : d i = 0
    · rw [Cert.zeroth,sum_eq_single_of_mem i (mem_univ i),ite_eq_left h] at h₀
      · exact h₀
      · intro j _ hj; split
        next he => exact hd j (he.trans h.symm) hj
        rfl
    · have hx : ∑ j, |rest a d j| < ((2^w:ℕ):ℤ) := by
        refine lt_of_le_of_lt ?_ ha
        exact sum_le_sum fun j _ => by unfold rest; split <;> simp
      have hy := ih hx h₁ (by omega) (by
        intro j e hj
        rw [rest]; split
        · rfl
        exact hd j (by omega) hj)
      rwa [rest,ite_eq_right h] at hy

theorem pack_nonneg {M : Table r} {h : ℤ} (hm : Small M h)
    (hb : r * (r:ℤ) * h < ↑(2^(lane-1):ℕ)) (hs : safe (lane-1) (r*r) (pack M))
    (i j : Fin r) : 0 ≤ M i j := by
  let a := fun p : Fin r × Fin r => M p.1 p.2
  let d := fun p : Fin r × Fin r => serial p.1 p.2
  have ha : ∑ p, |a p| < ((2^(lane-1):ℕ):ℤ) := by
    refine lt_of_le_of_lt (sum_le_sum fun p _ => hm p.1 p.2) ?_
    simpa [Fintype.card_prod] using hb
  have he : pack M = evalInt a d (Cert.base (lane-1)) := by
    rw [evalInt,Fintype.sum_prod_type]; rfl
  rw [he] at hs
  refine read_one ha hs (i,j) (serial_lt i j) ?_
  rintro ⟨u,v⟩ eq ne
  exact (ne (Prod.ext (serial_inj eq).1 (serial_inj eq).2)).elim

end Bilayer.Block.Twelve
