module

public import Bilayer.Reduction.Vertical

/-! Budget the difference of commutator columns at g and at zero. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (operator)
open Strand Pulse.Axis
open Dots (Dye)
open scoped Matrix.Norms.L2Operator
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {k : ℕ} {g : ℝ}

def col (g : ℝ) (i : Vertex n) (c : Dye) (k : ℕ) :=
  (adOp (operator n g))^[k] (spin i c)

def cap (k : ℕ) : ℝ := 4.001^k * k.factorial
def loss (g : ℝ) (k : ℕ) : ℝ := g*k*cap k / 4.001

theorem next_cap (k : ℕ) :
    cap (k+1) = 4.001*((k+1:ℕ):ℝ)*cap k := by
  simp only [cap,pow_succ,Nat.factorial_succ,Nat.cast_mul]; ring

theorem seed_pack (i : Vertex n) (c : Dye) :
    Pack (Vertex n) 1 1 (spin i c) := by
  refine .atom {i} (by simp) ?_ ?_
  · intro j hj b
    have h (t : Bool) : Commute (ladder j b) (ladder i t) :=
      ladder_commute (show j ≠ i by simpa using hj) b t
    cases c
    · exact ((h false).add_right (h true)).smul_right _
    · exact (((h false).sub_right (h true)).smul_right _).smul_right _
    exact ((h true).mul_right (h false)).sub_right ((h false).mul_right (h true))
  apply Pulse.norm_by_mass zero_le_one
  intro ψ
  rw [← Pulse.val_square,herm,sq,Pulse.val_one,one_pow,one_mul]

theorem col_pack (hg : g ≤ 0.001) (i : Vertex n) (c : Dye) (k : ℕ) :
    Pack (Vertex n) (k+1) (cap k) (col g i c k) := by
  induction k with
  | zero => simpa [cap,col] using seed_pack i c
  | succ k h =>
    rw [next_cap,col,Function.iterate_succ_apply']
    exact step_all hg h

theorem col_loss (hg : 0 ≤ g) (ht : g ≤ 0.001) (i : Vertex n) (c : Dye) (k : ℕ) :
    Pack (Vertex n) (k+1) (loss g k) (col g i c k - col 0 i c k) := by
  induction k with
  | zero => simpa [loss,col] using Pack.zero (X:=Vertex n) 1
  | succ k h =>
    have he := (step_all ht h).add (step_rung hg (col_pack (by norm_num : (0:ℝ) ≤ 0.001) i c k))
    have hid : 4.001*((k+1:ℕ):ℝ) * loss g k + g*(((k+1:ℕ):ℝ)*cap k) = loss g (k+1) := by
      rw [loss,loss,next_cap]; push_cast; ring
    rw [hid,ad_sub] at he
    have hz : ∀ A : Op (Vertex n), adOp (operator n g) A =
        adOp (operator n 0) A + adOp (vertical n g) A := by
      intro A; rw [add_vertical n g,linear_ad]
    have hv := hz (col 0 i c k)
    rw [hv,← sub_sub,sub_add_cancel] at he
    rw [col,col,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact he

end Sheet
end XY.Square.Layers
