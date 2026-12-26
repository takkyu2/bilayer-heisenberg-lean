module

public import Bilayer.Pole.Even
public import Bilayer.Dynamic.Transfer

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Dynamic Bilayer.Order

variable {n : ℕ} {d : Bool} {c : Coord n} {k : ℕ} {i : Vertex n} {a : Vertex n → ℝ}
set_option maxHeartbeats 400000

def cut (d : Bool) (c : Coord n) : Wall n := if d then .y c else .x c

def axis (d : Bool) (i : Vertex n) : Coord n := if d then i.1.2 else i.1.1

def strip (d : Bool) (c : Coord n) (k : ℕ) (i : Vertex n) :=
  ∃ l : ℕ, k ≤ l ∧ l+k ≤ n ∧ axis d i = c+l

def InStrip (d : Bool) (c : Coord n) (k : ℕ) (a : Vertex n → ℝ) :=
  ∀ i, a i ≠ 0 → strip d c k i

theorem strip_left (h : strip d c k i) : bank (cut d c) i = true := by
  have he : bank (cut d c) i = leftArc c (axis d i) := by cases d <;> rfl
  obtain ⟨l,_,hl,h⟩ := h
  have hn : l < side n := by unfold side; omega
  rw [he,leftArc,h,add_sub_cancel_left,ZMod.val_natCast_of_lt hn]
  exact decide_eq_true (by omega)

theorem bond_axis (d : Bool) (e : Bond n) :
    axis d (lastSite e) = axis d (firstSite e) ∨
      axis d (lastSite e) = axis d (firstSite e) - 1 ∨
      axis d (lastSite e) = axis d (firstSite e) + 1 := by
  rcases e with ⟨r,q⟩
  cases d <;> fin_cases q <;> simp [axis,firstSite,lastSite,displacement]

theorem shrink {j : Vertex n} (h : strip d c (k+1) i)
    (he : axis d j = axis d i ∨ axis d j = axis d i-1 ∨ axis d j = axis d i+1) :
    strip d c k j := by
  obtain ⟨l,hk,hl,hi⟩ := h
  rcases he with h|h|h
  · exact ⟨l,by omega,by omega,h.trans hi⟩
  · refine ⟨l-1,by omega,by omega,?_⟩
    rw [h,hi,Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one,add_sub_assoc]
  · refine ⟨l+1,by omega,by omega,?_⟩
    rw [h,hi,Nat.cast_add,Nat.cast_one,add_assoc]

theorem narrower {S : Vertex n → Prop} (h : ∀ i, S i → strip d c (k+1) i)
    (i : Vertex n) (hi : grow S i) : strip d c k i := by
  rcases hi with hs|⟨e,hs,hi⟩
  · exact shrink (h i hs) (.inl rfl)
  have he := bond_axis d e
  rcases hs with hs|hs <;> rcases hi with rfl|rfl
  · exact shrink (h _ hs) (.inl rfl)
  · exact shrink (h _ hs) he
  · apply shrink (h _ hs)
    rcases he with ht|ht|ht
    · exact .inl ht.symm
    · exact .inr (.inr (by rw [ht,sub_add_cancel]))
    · exact .inr (.inl (by rw [ht,add_sub_cancel_right]))
  · exact shrink (h _ hs) (.inl rfl)

theorem reach_strip (ha : InStrip d c k a) {m : ℕ} (j : ℕ) (hj : j+m = k) :
    ∀ i, reach a j i → strip d c m i := by
  induction j generalizing m with
  | zero =>
    rw [zero_add] at hj
    subst m
    exact ha
  | succ j ih => exact narrower (ih (m:=m+1) (by omega))

theorem enough (ha : InStrip d c k a) : Inside (cut d c) (reach a k) :=
  fun _ h => strip_left (reach_strip ha k (m:=0) (Nat.add_zero _) _ h)

theorem InStrip.onLeft (ha : InStrip d c k a) : OnLeft (cut d c) a :=
  fun i h => strip_left (ha i h)

end Bilayer.Pole
