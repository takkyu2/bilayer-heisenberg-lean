module

public import Bilayer.Dynamic.Frame

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Spatially averaged moments

All means here range over *both* sublattices, before the bulk limit.
A single summand need not be invariant under any spatial symmetry. -/

open scoped BigOperators

def around (u : Wave (box n g)) (k : ℕ) (x : Addr) :=
  𝔼 p : Pose n, data u (view p x) p.2 k
def S (u : Wave (box n g)) (x y : Addr) :=
  𝔼 p : Pose n, oneD u (view p x) (view p y)
def F (u : Wave (box n g)) (x y z w : Addr) :=
  𝔼 p : Pose n, twoD u (view p x) (view p y) (view p z) (view p w)

theorem S_join (u : Wave (box n g)) (t x y : Addr) :
    S u (join t x) (join t y) = S u x y := by
  exact Fintype.expect_equiv (reroot t) _ _ fun p => by simp only [view_join]

theorem F_join (u : Wave (box n g)) (t x y z w : Addr) :
    F u (join t x) (join t y) (join t z) (join t w) = F u x y z w := by
  exact Fintype.expect_equiv (reroot t) _ _ fun p => by simp only [view_join]

theorem S_orient (u : Wave (box n g)) (f : Frame) (x y : Addr) :
    S u (orient f x) (orient f y) = S u x y := by
  exact Fintype.expect_equiv (reorient f) _ _ fun p => by simp only [view_orient]

theorem F_orient (u : Wave (box n g)) (f : Frame) (x y z w : Addr) :
    F u (orient f x) (orient f y) (orient f z) (orient f w) = F u x y z w := by
  exact Fintype.expect_equiv (reorient f) _ _ fun p => by simp only [view_orient]

theorem sum_plane (f : Frame) (H : Addr → ℝ) :
    H (orient f east) + H (orient f north) + H (orient f west) + H (orient f south) =
      H east + H north + H west + H south := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [orient,turnCell,east,north,west,south] <;> abel

theorem radial_frame (f : Frame) (H : Addr → ℝ) (m : ℕ) (x : Addr) :
    radial (fun y => H (orient f y)) m x = radial H m (orient f x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [radial,ih,orient_join]
    exact congrArg Neg.neg (sum_plane f (fun y => radial H m (join (orient f x) y)))

theorem radial_sum {I : Type} [Fintype I] (f : I → Addr → ℝ) (m : ℕ) (x : Addr) :
    radial (fun y => ∑ i, f i y) m x = ∑ i, radial (f i) m x := by
  induction m generalizing x <;> simp_all only [radial,sum_neg_distrib,sum_add_distrib]

theorem radial_div (f : Addr → ℝ) (d : ℝ) (m : ℕ) (x : Addr) :
    radial (fun y => f y / d) m x = radial f m x / d := by
  induction m generalizing x <;> simp_all only [radial,neg_div,add_div]

theorem around_mean (u : Wave (box n g)) (k : ℕ) (x : Addr) :
    around u k x = (∑ f, central u k (orient f x)) / Fintype.card (Pose n) := by
  rw [around,expect_eq_sum_div_card,card_univ,Fintype.sum_prod_type]; rfl

theorem measured (u : Wave (box n g)) (k m : ℕ) (b : Bool) :
    (𝔼 p, symbol m b p * spectrum u p k) = filtered (around u k) m b := by
  rw [expect_eq_sum_div_card,transfer,card_univ]
  have eq : around u k = fun y => (∑ f, central u k (orient f y)) / Fintype.card (Pose n) :=
    funext (around_mean u k)
  have hr (x : Addr) : radial (around u k) m x =
      (∑ f, radial (central u k) m (orient f x)) / Fintype.card (Pose n) := by
    rw [eq,radial_div,radial_sum (fun f y => central u k (orient f y))]
    simp only [radial_frame]
  cases b <;> simp [filtered,hr,Pose,Frame,Fintype.card_prod] <;> field_simp

end Bilayer.Dynamic
