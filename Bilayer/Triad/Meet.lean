module

public import Bilayer.Triad.Vectors

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open Lin

variable {u : Wave (box n g)} {i j a b c d : Addr}

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

def contracted (i j a b d : Addr) : Lin :=
  if b = d then diff (mul 3 (s i j)) (mul 2 (f i j a b))
  else f i j b d

theorem same_first (i a b c d : Addr) :
    form (spin u i a b) (spin u i c d) = 3 * F u a b c d := by
  unfold form spin F
  rw [mul_expect]
  refine expect_congr rfl fun p _ => ?_
  erw [X_adj,← mul_apply_eq_comp,XX,one_apply_eq_self]
  rfl

include hn hg hu

theorem contracted_val (hi : Near i) (hj : Near j) (ha : Near a) (hb : Near b) (hd : Near d)
    (h₁ : i ≠ a) (h₂ : i ≠ b) (h₃ : i ≠ d)
    (h₄ : j ≠ a) (h₅ : j ≠ b) (h₆ : j ≠ d) (h : a ≠ b) (e : a ≠ d) :
    Lin.val u (contracted i j a b d) = form (spin u i a b) (spin u j a d) := by
  obtain ⟨z,hz,he⟩ := alignment hg hu
  have h₇ (p : Pose n) : Commute (scalar (P:=box n g) (view p a) (view p b))
      (scalar (view p i) (view p j)) :=
    off (apart hn ha hi h₁.symm p) (apart hn ha hj h₄.symm p)
      (apart hn hb hi h₂.symm p) (apart hn hb hj h₅.symm p)
  unfold contracted
  split
  next hd' =>
    subst d
    simp only [val_diff,val_mul,val_f hn hu.1,val_s hu.1,S,F,mul_expect,
      ← expect_sub_distrib,form]
    push_cast
    refine expect_congr rfl fun p _ => ?_
    exact ((triple hz he _ _ _ _ _ _).trans (repeated u (apart hn ha hb h p) (h₇ p))).symm
  next hd' =>
    rw [val_f hn hu.1]
    refine expect_congr rfl fun p _ => ?_
    exact ((triple hz he _ _ _ _ _ _).trans
      (shared u (apart hn ha hb h p) (apart hn ha hd e p) (apart hn hb hd hd' p)
        (h₇ p) (off (apart hn ha hi h₁.symm p) (apart hn ha hj h₄.symm p)
          (apart hn hd hi h₃.symm p) (apart hn hd hj h₆.symm p)))).symm

end Bilayer.Dynamic.Triad
