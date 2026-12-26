module

public import Bilayer.Folding
public import Bilayer.Bonds

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.RP
open Zigzag

/-!
# Bond mirrors on an even circle

The two walls are both included. The proof works for a two-point circle,
where the two directed occurrences of a bond hit opposite walls.
-/

variable {n : ℕ}

def leftArc (c x : Coord n) : Bool := decide ((x-c).val ≤ n)

def turn (c x : Coord n) : Coord n := c - 1 - (x-c)

@[simp] theorem turn_turn (c x : Coord n) : turn c (turn c x) = x := by
  unfold turn
  abel

theorem last (n : ℕ) : (-1 : Coord n).val = side n - 1 := by
  have hs := NeZero.pos (side n)
  have h (k : ℕ) (hk : 0 < k) :
      (-1 : ZMod k).val = k - 1 := by
    cases k
    · omega
    · exact ZMod.val_neg_one _
  exact h _ hs

@[simp] theorem arc_reflect (c x : Coord n) : leftArc c (turn c x) = !leftArc c x := by
  have h : (x-c).val ≤ (-1 : Coord n).val := by rw [last]; exact Nat.le_sub_one_of_lt (ZMod.val_lt _)
  unfold leftArc
  rw [show turn c x - c = -1 - (x-c) by unfold turn; abel, ZMod.val_sub h, last]
  have hs : side n = 2*(n+1) := rfl
  by_cases e : (x-c).val ≤ n
  · have h' : ¬ side n - 1 - (x-c).val ≤ n := by omega
    simp [h',e]
  · have h' : side n - 1 - (x-c).val ≤ n := by omega
    simp [h',e]

theorem arc_cross (c x : Coord n) (h : leftArc c x ≠ leftArc c (x+1)) :
    turn c x = x+1 := by
  let y := x-c
  have h₁ : (1 : Coord n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by unfold side; omega)]
  have hd : decide (y.val ≤ n) ≠ decide ((y+1).val ≤ n) := by
    simpa only [leftArc, show x+1-c = x-c+1 by abel, y] using h
  have hv : (y+1).val = 0 ∨ (y+1).val = n+1 := by
    have hy := ZMod.val_lt y
    rcases lt_or_ge (y.val + (1 : Coord n).val) (side n) with hlt | hge
    · rw [ZMod.val_add_of_lt hlt,h₁] at hd ⊢
      by_cases e : y.val ≤ n
      · right; by_contra f; simp [e,show y.val+1 ≤ n by omega] at hd
      · simp [e, show ¬ y.val + 1 ≤ n by omega] at hd
    · left
      rw [ZMod.val_add_of_le hge,h₁]
      rw [h₁] at hge
      unfold side at *
      omega
  have ht : (y+1)+(y+1) = 0 := by
    rw [← ZMod.natCast_zmod_val (y+1), ← Nat.cast_add]
    rcases hv with h₀|h₀
    · simp [h₀]
    rw [h₀,← two_mul]
    exact ZMod.natCast_self (side n)
  unfold turn
  dsimp only [y] at ht
  linear_combination -ht

theorem arc_seam (c : Coord n) : leftArc c c ≠ leftArc c (c-1) := by
  unfold leftArc
  rw [sub_self, show c-1-c = -1 by abel, last, ZMod.val_zero]
  have h : ¬side n - 1 ≤ n := by unfold side; omega
  simp [h]


theorem arc_cross_minus (c x : Coord n) (h : leftArc c x ≠ leftArc c (x-1)) :
    turn c x = x-1 := by
  have h' := arc_cross c (x-1) (by rw [sub_add_cancel]; exact Ne.symm h)
  rw [sub_add_cancel] at h'
  exact (congrArg (turn c) h').symm.trans (turn_turn c _)

section
variable {V : Type} (f : V → V) (b : V → Bool) (hf : Function.Involutive f)
  (hb : ∀ i, b (f i) = !b i)

abbrev Retained (b : V → Bool) := {v : V // b v = true}

def divide (hb : ∀ i, b (f i) = !b i) (x : V) : Retained b ⊕ Retained b :=
  if h : b x then .inl ⟨x,h⟩ else .inr ⟨f x,by simp [hb,h]⟩

def halves (hf : Function.Involutive f) (hb : ∀ i, b (f i) = !b i) :
    V ≃ Retained b ⊕ Retained b where
  toFun := divide f b hb
  invFun := Sum.elim Subtype.val (fun x => f x.val)
  left_inv x := by
    unfold divide
    split
    · rfl
    · exact hf x
  right_inv := by
    rintro (⟨x,hx⟩|⟨x,hx⟩) <;> simp [divide,hx,hb,hf x]

include hf hb in
theorem halves_left (x : V) : (halves f b hf hb x).isLeft = b x := by
  simp only [halves, Equiv.coe_fn_mk, divide]
  split <;> simp_all

include hf hb in
theorem halves_mirror (x : V) :
    halves f b hf hb (f x) = Equiv.sumComm _ _ (halves f b hf hb x) := by
  by_cases hx : b x <;> simp [halves,divide,hb,hx,hf x]

end

end Bilayer.RP
