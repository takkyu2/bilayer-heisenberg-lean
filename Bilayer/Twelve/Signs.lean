module

public import Bilayer.Twelve.Parity

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! A and B reflect the two coordinates of a 3 by 4 rectangle.
On a 3 by 2 by 2 slab B reflects the row and exchanges the layers.
The additional generator D exchanges the layers independently. -/

abbrev Color := Bool × Bool × Bool × Option Bool

def exchangeA : Pin → Pin := ![8,9,10,11,4,5,6,7,0,1,2,3]
def exchangeB : Pin → Pin := ![3,2,1,0,7,6,5,4,11,10,9,8]
def exchangeD : Pin → Pin := ![1,0,3,2,5,4,7,6,9,8,11,10]

theorem involA : Function.Involutive exchangeA := by unfold Function.Involutive; decide +kernel
theorem involB : Function.Involutive exchangeB := by unfold Function.Involutive; decide +kernel
theorem commuteAB : ∀ i, exchangeA (exchangeB i) = exchangeB (exchangeA i) := by decide +kernel

theorem involD : Function.Involutive exchangeD := by unfold Function.Involutive; decide +kernel
theorem commuteAD : ∀ i, exchangeA (exchangeD i) = exchangeD (exchangeA i) := by decide +kernel
theorem commuteBD : ∀ i, exchangeB (exchangeD i) = exchangeD (exchangeB i) := by decide +kernel

def dPin := involD.toPerm
def D (x : Bits) := moveBits dPin x

theorem D_twice : Function.Involutive D := by
  intro x
  exact funext fun i => congrArg x (involD i)

def aPin := involA.toPerm
def bPin := involB.toPerm
def A (x : Bits) := moveBits aPin x
def B (x : Bits) := moveBits bPin x

theorem A_twice : Function.Involutive A := by
  intro x
  exact funext fun i => congrArg x (involA i)

theorem B_twice : Function.Involutive B := by
  intro x
  exact funext fun i => congrArg x (involB i)

theorem BA : Function.Commute B A := fun x => funext fun i => congrArg x (commuteAB i)
theorem CA : Function.Commute complement A := fun _ => rfl
theorem CB : Function.Commute complement B := fun _ => rfl

theorem DA : Function.Commute D A := fun x => funext fun i => congrArg x (commuteAD i)
theorem DB : Function.Commute D B := fun x => funext fun i => congrArg x (commuteBD i)
theorem DC : Function.Commute D complement := fun _ => rfl

def paired (full : Bool) (L : Hamilton) := if full then L ++ rename dPin L else L

def evenForm (full : Bool) (L : Hamilton) :=
  let N := paired full L
  let M := N ++ rename bPin N
  M ++ rename aPin M

def HasColor (d : Color) (v : Bits → ℝ) :=
  Middle v ∧ SignRule A d.1 v ∧ SignRule B d.2.1 v ∧ SignRule complement d.2.2.1 v ∧
    (∀ b, d.2.2.2 = some b → SignRule D b v)

def AtColor (L : Hamilton) (d : Color) := ∀ v, HasColor d v → 0 ≤ form L v

def AllColors (full : Bool) (L : Hamilton) := ∀ a b c : Bool,
    if full then ∀ d, AtColor L (a,b,c,some d) else AtColor L (a,b,c,none)

variable {full : Bool}

theorem cutD {L : Hamilton} (h : AllColors full L) (a b c : Bool)
    {v : Bits → ℝ} (hm : Middle v) (ha : SignRule A a v) (hb : SignRule B b v)
    (hc : SignRule complement c v) : 0 ≤ form (paired full L) v := by
  specialize h a b c
  cases full with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at h
    exact h v ⟨hm,ha,hb,hc,by simp⟩
  | true =>
    simp only [↓reduceIte] at h
    have he (d) := h d (project D d v)
      ⟨hm.project (move_middle dPin) d,ha.keep DA d,hb.keep DB d,hc.keep DC d,by
        intro d' hd
        obtain rfl := Option.some.inj hd
        exact project_sign D_twice _ _⟩
    have hf := add_nonneg (he false) (he true)
    rw [project_sum] at hf
    change 0 ≤ 2 * (form L v + form L (v ∘ moveBits dPin)) at hf
    rw [moved] at hf
    change 0 ≤ form (L ++ rename dPin L) v
    rw [form_append]
    exact nonneg_of_mul_nonneg_right hf (by norm_num)

theorem cutC {L : Hamilton} {a b : Bool} (h : AllColors full L)
    {v : Bits → ℝ} (hm : Middle v) (ha : SignRule A a v) (hb : SignRule B b v) :
    0 ≤ form (paired full L) v := by
  have he (c) := cutD h a b c (hm.project complement_middle c) (ha.keep CA c) (hb.keep CB c)
    (project_sign complement_twice c v)
  have z := project_sum (paired full L) complement v
  rw [complement_form] at z
  linarith only [z,he false,he true]

theorem cutB {L : Hamilton} {a : Bool} (h : AllColors full L)
    {v : Bits → ℝ} (hm : Middle v) (ha : SignRule A a v) :
    0 ≤ form (paired full L ++ rename bPin (paired full L)) v := by
  have he (b) := cutC (b:=b) h (hm.project (move_middle bPin) b) (ha.keep BA b)
    (project_sign B_twice b v)
  have hf := add_nonneg (he false) (he true)
  rw [project_sum,moved] at hf
  rw [form_append]
  exact nonneg_of_mul_nonneg_right hf (by norm_num)

theorem all_colors {L : Hamilton} (h : AllColors full L) : MiddlePos (evenForm full L) := by
  intro v hm
  have he (a) := cutB (a:=a) h (hm.project (move_middle aPin) a)
    (project_sign A_twice a v)
  have hf := add_nonneg (he false) (he true)
  rw [project_sum,moved] at hf
  unfold evenForm
  rw [form_append]
  exact nonneg_of_mul_nonneg_right hf (by norm_num)

end Bilayer.Block.Twelve
