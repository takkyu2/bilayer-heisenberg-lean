module

public import Bilayer.Twelve.Signs
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reference enumeration of the balanced words and application of a swap -/

def bits (m : ℕ) : Bits := fun i => m.testBit i

theorem bij : Function.Bijective (fun i : Fin 4096 => bits i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j h
    refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
    by_cases hk : k < 12
    · exact congrFun h ⟨k,hk⟩
    have hp : 4096 ≤ 2^k := calc
      _ = 2^12 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le hp),
        Nat.testBit_eq_false_of_lt (j.isLt.trans_le hp)]
  · simp [Bits,Pin]

def words12 : Fin 4096 ≃ Bits := Equiv.ofBijective _ bij

def ones (m : ℕ) := ((List.range 12).map fun k => (m.testBit k).toNat).sum
def balanced : List ℕ := (List.range 4096).filter fun m => ones m == 6

theorem ones_eq (m : ℕ) : ones m = count (bits m) := by
  rw [ones,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,sum_range]
  rfl

theorem mem_balanced {m : ℕ} : m ∈ balanced ↔ m < 4096 ∧ count (bits m) = 6 := by
  simp [balanced,ones_eq]

theorem eq_mask {f : Bits → ℝ} (h : Middle f) (t : Bits → ℝ) :
    ∑ x, f x * t x = (balanced.map fun m => f (bits m) * t (bits m)).sum := by
  rw [← Equiv.sum_comp words12]
  change ∑ i : Fin 4096, f (bits i) * t (bits i) = _
  rw [Fin.sum_univ_eq_sum_range (fun m => f (bits m) * t (bits m))]
  have hb : balanced.Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hb]
  refine (sum_subset (s₁ := balanced.toFinset) ?_ ?_).symm
  · exact fun m hm => mem_range.mpr (mem_balanced.mp (List.mem_toFinset.mp hm)).1
  · intro m hm hmb
    have hne : count (bits m) ≠ 6 :=
      fun a => hmb (List.mem_toFinset.mpr (mem_balanced.mpr ⟨mem_range.mp hm,a⟩))
    simp [h _ hne]

def bitSwap (i j : Pin) (m : ℕ) :=
  if m.testBit i == m.testBit j then m else m ^^^ (2^i.val) ^^^ (2^j.val)

theorem bitSwap_eq (i j : Pin) (m : ℕ) : bits (bitSwap i j m) = bits m ∘ Equiv.swap i j := by
  ext k
  rw [bitSwap]
  split
  next h =>
    rw [Function.comp_apply,Equiv.apply_swap_eq_self (show bits m i = bits m j from by simpa [bits] using h)]
  next h =>
    have hne : i ≠ j := by intro e; subst j; simp at h
    have hi : m.testBit i ≠ m.testBit j := by simpa using h
    simp only [bits,Nat.testBit_xor,Nat.testBit_two_pow,Fin.val_inj,Function.comp_apply,
      Equiv.swap_apply_def]
    by_cases hki : k = i
    · subst k; simp [Ne.symm hne]; revert hi; cases m.testBit i <;> cases m.testBit j <;> decide
    by_cases hkj : k = j
    · subst k; simp [hne,Ne.symm hne]; revert hi; cases m.testBit i <;> cases m.testBit j <;> decide
    simp [hki,hkj,Ne.symm hki,Ne.symm hkj]

def act (w : Mask4) (m : ℕ) :=
  bitSwap w.2.2.1 w.2.2.2 (bitSwap w.1 w.2.1 m)

theorem bits_act (w : Mask4) (m : ℕ) : bits (act w m) = turnBits w (bits m) := by
  rw [act,bitSwap_eq,bitSwap_eq]
  rfl

end Bilayer.Block.Twelve
