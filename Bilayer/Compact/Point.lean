module

public import Bilayer.Diagram.Three

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

/-! # Unsigned coordinates for the matching computation

The two digits are biased by 32. Only representatives whose digits
fit in the chosen chart are accepted.
-/

abbrev digit (x : ℕ) : ℤ := (x:ℤ) - 32

def pt (x : ℕ) : Cell := (digit (x/64), digit (x%64))

def addr (x y : ℕ) := 64*x+y

abbrev origin := 2080
abbrev right := 2144

theorem pt_origin : pt origin = 0 := by decide
theorem pt_right : pt right = east := by decide

theorem pt_addr {y : ℕ} (x : ℕ) (h : y < 64) :
    pt (addr x y) = (digit x,digit y) := by
  unfold pt addr digit
  congr 2 <;> omega

theorem pt_inj : Injective pt := by
  intro a b h
  simp only [pt,digit,Prod.mk.injEq] at h
  omega

def turn (u : ℕ) := addr (u%64) (u/64)

theorem pt_turn {u : ℕ} (h : u < 4096) : pt (turn u) = (pt u).swap := by
  rw [turn,pt_addr _ (by omega)]
  rfl

def line (c : Chart) (x y z : ℕ) :=
  if c.periodic then 32 + ((x+z+(32+y)*(c.m-1)) % c.m) else x+z-y

def insideLine (x y z : ℕ) := Nat.ble y (x+z) && Nat.ble (x+z) (y+63)

theorem digit_line (c : Chart) (hm : 0 < c.m) (x y z : ℕ) (ok : insideLine x y z) :
    digit (line c x y z) =
      if c.periodic then (digit x-digit y+digit z) % (c.m:ℤ)
      else digit x-digit y+digit z := by
  unfold line digit
  split
  · have hp : (c.m:ℤ) - ↑(c.m-1:ℕ) = 1 := by omega
    have he : (↑(x+z+(32+y)*(c.m-1):ℕ):ℤ) =
        (x:ℤ)-32-(y-32)+(z-32)+(32+y)*c.m := by
      push_cast
      rw [show (↑(c.m-1:ℕ):ℤ) = c.m-1 from by omega]
      ring
    rw [Nat.cast_add,Int.natCast_emod,he,Int.add_mul_emod_self_right]
    norm_num
  simp [insideLine] at ok
  omega

theorem line_bound {c : Chart} (hm : 0 < c.m) (hb : c.m ≤ 32)
    {x y z : ℕ} (ok : insideLine x y z) : line c x y z < 64 := by
  unfold line
  split
  · have := Nat.mod_lt (x+z+(32+y)*(c.m-1)) hm
    omega
  simp [insideLine] at ok
  omega

def move (c : Chart) (a b u : ℕ) :=
  addr (line c (a/64) (b/64) (u/64)) (line c (a%64) (b%64) (u%64))

def movable (a b u : ℕ) :=
  insideLine (a/64) (b/64) (u/64) && insideLine (a%64) (b%64) (u%64)

def limited (c : Chart) := 0 < c.m ∧ c.m ≤ 32

theorem pt_move {c : Chart} (hc : limited c) {a b u : ℕ} (ok : movable a b u) :
    pt (move c a b u) = c.reduce (pt a - pt b + pt u) := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
  rw [move,pt_addr _ (line_bound hc.1 hc.2 hy),digit_line c hc.1 _ _ _ hx,
    digit_line c hc.1 _ _ _ hy,Chart.reduce]
  split <;> rfl

def usablePt (m u : ℕ) :=
  Nat.ble 34 (m+u/64) && Nat.ble (u/64) (31+m) &&
    Nat.ble 33 (m+u%64) && Nat.ble (u%64) (31+m)

theorem safe_pt {c : Chart} {u : ℕ} (h : usablePt c.m u) : safe c (pt u) := by
  simp [usablePt] at h
  simp only [safe,pt,digit,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> exact decide_eq_true (by omega)

end Bilayer.Triplet.Cluster.Diagram.Compact
