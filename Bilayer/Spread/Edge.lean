module

public import Bilayer.Spread.Site

/-! A matching can move a contribution by one lattice step. Internal edges are counted at most twice. -/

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


variable {P : Test n} {f : Rung n → ℕ}

theorem cover_sum {X Y : Type} [DecidableEq Y] (a : X → Y) (v : Y → ℝ)
    (F : X → ℝ) (T : Finset X) (hn : ∀ x, 0 ≤ F x) (h : ∀ x ∈ T, v (a x) ≤ F x) :
    ∑ y ∈ T.image a, v y ≤ ∑ x ∈ T, F x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    specialize ih (fun y hy => h _ (mem_insert_of_mem hy))
    rw [image_insert,sum_insert hx]
    by_cases e : a x ∈ t.image a
    · rw [insert_eq_of_mem e]
      exact ih.trans (le_add_of_nonneg_left (hn x))
    rw [sum_insert e]
    exact add_le_add (h _ (mem_insert_self ..)) ih

def other (d : Fin 5) (i : Vertex n) :=
  if i.2 then i.1 + Bilayer.RP.displacement n d else i.1 - Bilayer.RP.displacement n d

def unitStep (g : ℝ) (d : Fin 5) (A : Op (Vertex n)) (r : Rung n) :=
  (amount g (r,d):ℂ) • adOp (Bilayer.Pole.term (r,d)) A

theorem expand_site (d : Fin 5) {i : Vertex n} (hi : i ∈ S) (f : Rung n → ℕ) :
    let e := (startOf d i,d)
    let T := insert (firstSite e) (insert (lastSite e) S)
    T.card ≤ S.card + 1 ∧ mass f T ≤ mass f S + f (other d i) := by
  rcases i with ⟨r,_|_⟩
  · simp only [firstSite,lastSite,startOf,other,Bool.false_eq_true,ite_false]
    rw [insert_comm,insert_eq_of_mem hi]
    exact ⟨card_insert_le ..,mass_insert ..⟩
  simp only [firstSite,lastSite,startOf,other,ite_true,add_sub_cancel_right]
  rw [insert_eq_of_mem hi]
  exact ⟨card_insert_le ..,mass_insert ..⟩

theorem unit_price (hp : Price P (m+1) R f) (hr : 0 ≤ R)
    (hs : S.card ≤ m) (ha : Based S A) (g : ℝ) (d : Fin 5) {i : Vertex n} (hi : i ∈ S) :
    P.eval (unitStep g d A (startOf d i)) ≤
      R * ‖A‖ * ((Bilayer.box n g).w d * (mass f S + f (other d i))) := by
  have he := expand_site d hi f
  let e : Bond n := (startOf d i,d)
  have h := hp (he.1.trans (Nat.add_le_add_right hs 1)) (ha.next e (amount g e:ℂ))
  have ht := (Bilayer.box n g).nn d
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,show amount g e = (Bilayer.box n g).w d from rfl,
    abs_of_nonneg ht] at h
  refine h.trans ?_
  rw [show R * ‖A‖ * ((Bilayer.box n g).w d * (mass f S + f (other d i))) =
    R * ((Bilayer.box n g).w d * ‖A‖) * (mass f S + f (other d i)) by ring]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Bilayer.Layer.step_bound A e) ht) hr)
    he.2 (mass_nn ..) (by positivity)

theorem direction (hp : Price P (m+1) R f) (hr : 0 ≤ R)
    (hs : S.card ≤ m) (ha : Based S A) (g : ℝ) (d : Fin 5) :
    P.eval (∑ q, unitStep g d A q) ≤
      R * ‖A‖ * ∑ i ∈ S, ((Bilayer.box n g).w d * (m * (f i.1:ℝ) + f (other d i))) := by
  have hz : ∀ q ∈ univ, q ∉ S.image (startOf d) → unitStep g d A q = 0 := by
    intro q _ hq
    rw [unitStep,Bilayer.Pole.remote (S:=fun i => i ∈ S) (fun i hi b => (ha.sites i hi b).symm)
        (mt (Bilayer.Layer.from_set d q).mpr hq),smul_zero]
  rw [← sum_subset (subset_univ (S.image (startOf d))) hz]
  have ht := (Bilayer.box n g).nn d
  have hm := mass_nn f S
  refine (P.sum _ _).trans ((cover_sum (startOf d) (fun q => P.eval (unitStep g d A q))
    (fun i => R * ‖A‖ * ((Bilayer.box n g).w d * (mass f S + f (other d i)))) S
    (fun _ => by positivity) (fun _ => unit_price hp hr hs ha g d)).trans ?_)
  rw [← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,
    ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hm) le_rfl) ht) (by positivity)

end XY.Square.Layers.Sheet.Spread
