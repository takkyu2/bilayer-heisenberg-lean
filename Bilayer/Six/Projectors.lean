module

public import Bilayer.Six.Size

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-- Four times the projector onto the singlet (true) or triplet (false)
of a pair of physical spins. -/
def chooseSpin (s : Bool) (i j : Site P) (w : Wave P) :=
  if s then w - scalar i j w else w+w+w + scalar i j w

def constant (s : Bool) : ℤ := if s then 1 else 3
def sign (s : Bool) : ℤ := if s then -1 else 1

theorem on_right (s : Bool) (i j : Site P) (v w : Wave P) :
    prodR v (chooseSpin s i j w) =
      (constant s:ℝ) * prodR v w + (sign s:ℝ) * prodR v (scalar i j w) := by
  cases s <;> simp [chooseSpin,constant,sign,sub_right,add_right] <;> ring

theorem square (s : Bool) {i j : Site P} (h : i ≠ j) (v w : Wave P) :
    prodR (chooseSpin s i j v) (chooseSpin s i j w) =
      4 * prodR v (chooseSpin s i j w) := by
  cases s <;> simp only [chooseSpin,Bool.false_eq_true,ite_false,ite_true,sub_left,add_left,
    scalar_adj,scalar_square h,add_right,sub_right] <;> ring

theorem move {i j k l : Site P} (s t : Bool) (hc : Commute (scalar i j) (scalar k l))
    (v : Wave P) : chooseSpin s i j (chooseSpin t k l v) =
      chooseSpin t k l (chooseSpin s i j v) := by
  have h : scalar i j (scalar k l v) = scalar k l (scalar i j v) := by
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp]
  cases s <;> cases t <;>
    simp only [chooseSpin,Bool.false_eq_true,ite_false,ite_true,map_add,map_sub,h] <;> abel

theorem triple_nonneg {i j k l x y : Site P} (s t r : Bool)
    (hi : i ≠ j) (hk : k ≠ l) (hx : x ≠ y)
    (h₁ : Commute (scalar i j) (scalar k l))
    (h₂ : Commute (scalar i j) (scalar x y))
    (h₃ : Commute (scalar k l) (scalar x y))
    (w : Wave P) :
    0 ≤ prodR w (chooseSpin s i j (chooseSpin t k l (chooseSpin r x y w))) := by
  let v := chooseSpin t k l (chooseSpin r x y w)
  have h := prodR_nn (chooseSpin s i j v)
  dsimp only [v] at h
  rw [square s hi,move s t h₁,square t hk,move s r h₂,move t r h₃,square r hx,
    ← move t r h₃,← move s r h₂,← move s t h₁] at h
  linarith only [h]

theorem for_six {i j k l x y : Site P} (s t r : Bool)
    (h : [i,j,k,l,x,y].Nodup) (w : Wave P) :
    0 ≤ prodR w (chooseSpin s i j (chooseSpin t k l (chooseSpin r x y w))) := by
  simp at h
  apply triple_nonneg
  all_goals first | (apply commute_apart <;> grind) | grind

end Bilayer.Dynamic.Six
