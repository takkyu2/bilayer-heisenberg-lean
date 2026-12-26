module

public import Bilayer.Spread.Path

/-! Propagate a nonnegative test backwards along the iterated commutator. The second recursion marks the first rung term in a difference. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Matrix
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Sheet.Spread
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator amount firstSite lastSite)
open Bilayer.Layer (startOf)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 900000
variable {w : World} {n m k l : ℕ} {g R : ℝ}
variable {A B : Op (Vertex n)} {S : Finset (Vertex n)}


section
variable {X : Type} [Add X] [Sub X] (a b : X)

def walk : ℕ → (X → ℕ) → X → ℕ
  | 0, f => f
  | k+1, f => walk k (move a b (k+1) f)

def marked : ℕ → (X → ℕ) → X → ℕ
  | 0, _ => fun _ => 0
  | k+1, f => fun x => marked k (move a b (k+1) f) x + walk a b k (stay (k+1) f) x
end

abbrev run (n : ℕ) := walk (Bilayer.ex n) (Bilayer.ey n)
abbrev diff (n : ℕ) := marked (Bilayer.ex n) (Bilayer.ey n)

variable {P : Test n} {f : Rung n → ℕ}

theorem Price.pass (hr : 0 ≤ R) (hn : 0 < n) (ht : g ≤ 0.001)
    (hp : Price P (k+1) R f) (i : Vertex n) (c : Dye) :
    P.eval (col g i c k) ≤ R * run n k f i.1 / 1000^k := by
  induction k generalizing P R f with
  | zero => simpa only [col,Function.iterate_zero_apply,run,walk,pow_zero,div_one]
      using hp.seed hr i c
  | succ k ih =>
    have h := ih (show 0 ≤ R / 1000 by positivity) (hp.all hr hn ht)
    change P.eval (adOp _ _) ≤ _ at h
    rw [col,Function.iterate_succ_apply',run,walk]
    refine h.trans (le_of_eq ?_)
    rw [pow_succ]
    unfold run
    ring

theorem next_sub (n : ℕ) (g : ℝ) (i : Vertex n) (c : Dye) (k : ℕ) :
    col g i c (k+1) - col 0 i c (k+1) =
    adOp (operator n g) (col g i c k - col 0 i c k) +
    adOp (vertical n g) (col 0 i c k) := by
  have hv : adOp (operator n g) (col 0 i c k) =
      adOp (operator n 0) (col 0 i c k) + adOp (vertical n g) (col 0 i c k) := by
    rw [add_vertical n g,linear_ad]
  rw [ad_sub,hv,col,col,Function.iterate_succ_apply',Function.iterate_succ_apply']
  unfold col
  abel

theorem Price.difference (hr : 0 ≤ R) (hn : 0 < n) (hg : 0 ≤ g) (ht : g ≤ 0.001)
    (hp : Price P (k+1) R f) (i : Vertex n) (c : Dye) :
    P.eval (col g i c k - col 0 i c k) ≤ R * g * diff n k f i.1 / 1000^k := by
  induction k generalizing P R f with
  | zero => simp [col,diff,marked,P.zero]
  | succ k ih =>
    have h₁ := ih (show 0 ≤ R / 1000 by positivity) (hp.all hr hn ht)
    have h₂ := (hp.rung hr hg).pass (by positivity) hn (show (0:ℝ) ≤ 0.001 by norm_num) i c
    rw [next_sub,diff,marked,Nat.cast_add]
    refine (P.add _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    rw [pow_succ]
    unfold run diff
    ring

end XY.Square.Layers.Sheet.Spread
