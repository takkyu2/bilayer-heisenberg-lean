module

public import Bilayer.Spread.Edge

/-! The bounds for a full step and a single vertical step are integer operators, scaled by 1000. -/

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


def move {X : Type} [Add X] [Sub X] (a b : X) (m : ℕ) (f : X → ℕ) (x : X) :=
  (4001*m+1)*f x + 1000*(f (x+a) + f (x+b) + f (x-a) + f (x-b))

def stay {X : Type} (m : ℕ) (f : X → ℕ) (x : X) := 1000*(m+1)*f x

variable {P : Test n} {f : Rung n → ℕ}

theorem move_bound (hn : 0 < n) (ht : g ≤ 0.001) (m : ℕ) (f : Rung n → ℕ) (i : Vertex n) :
    (∑ d, (Bilayer.box n g).w d * (m * (f i.1:ℝ) + f (other d i))) ≤
      (move (Bilayer.ex n) (Bilayer.ey n) m f i.1:ℝ)/1000 := by
  have hr : max g 0 ≤ 0.001 := max_le ht (by norm_num)
  have hb : max g 0 * (m * (f i.1:ℝ) + f i.1) ≤ 0.001 * (m * (f i.1:ℝ) + f i.1) :=
    mul_le_mul_of_nonneg_right hr (by positivity)
  rcases i with ⟨⟨x,y⟩,_|_⟩ <;>
    norm_num [move,other,Fin.sum_univ_five,Bilayer.box,Bilayer.cost,hn.ne',
      Bilayer.ex,Bilayer.ey,Bilayer.wrap,Bilayer.RP.displacement,Prod.mk_add_mk,Prod.mk_sub_mk,
      sub_eq_add_neg] at hb ⊢ <;>
    linarith only [hb]

theorem Price.all (hp : Price P (m+1) R f) (hr : 0 ≤ R) (hn : 0 < n) (ht : g ≤ 0.001) :
    Price (P.pull (operator n g)) m (R/1000) (move (Bilayer.ex n) (Bilayer.ey n) m f) := by
  intro S A hs ha
  change P.eval (adOp _ A) ≤ _
  rw [operator_step]
  have hh := (P.sum univ (fun d => ∑ q, unitStep g d A q)).trans
    (sum_le_sum (fun d _ => direction hp hr hs ha g d))
  refine hh.trans ?_
  rw [← mul_sum,sum_comm,mass,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  convert mul_le_mul_of_nonneg_left (move_bound hn ht m f i) (show 0 ≤ R * ‖A‖ by positivity)
    using 1
  ring

theorem Price.rung (hp : Price P (m+1) R f) (hr : 0 ≤ R) (hg : 0 ≤ g) :
    Price (P.pull (vertical n g)) m (R*g/1000) (stay m f) := by
  intro S A hs ha
  change P.eval (adOp _ A) ≤ _
  have h : adOp (vertical n g) A = ∑ q, unitStep g 0 A q := by
    rw [vertical,sum_ad]
    simp only [unitStep,adOp,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  rw [h]
  refine (direction hp hr hs ha g 0).trans (le_of_eq ?_)
  rw [mass,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : other 0 i = i.1 := by
    rw [other,show Bilayer.RP.displacement n 0 = 0 from rfl]
    simp
  rw [show (Bilayer.box n g).w 0 = g from max_eq_left hg,e,stay]
  push_cast
  ring

end XY.Square.Layers.Sheet.Spread
