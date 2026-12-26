module

public import Bilayer.Block.Parity

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Eight real tests for a reflection-averaged Hamiltonian

The two ten-site patches have the same two commuting site permutations
after numbering their sites appropriately. No invariance of the candidate
integer coefficients is needed. -/

abbrev Color := Bool × Bool × Bool

def exchangeA : Pin → Pin := ![1,0,3,2,5,4,7,6,9,8]
def exchangeB : Pin → Pin := ![0,1,2,3,4,5,8,9,6,7]

theorem involA : Function.Involutive exchangeA := by unfold Function.Involutive; decide +kernel
theorem involB : Function.Involutive exchangeB := by unfold Function.Involutive; decide +kernel
theorem commuteAB : ∀ i, exchangeA (exchangeB i) = exchangeB (exchangeA i) := by decide +kernel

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

def evenForm (L : Hamilton) :=
  let M := L ++ rename bPin L
  M ++ rename aPin M

def HasColor (d : Color) (v : Bits → ℝ) :=
  Middle v ∧ SignRule A d.1 v ∧ SignRule B d.2.1 v ∧ SignRule complement d.2.2 v

def AtColor (L : Hamilton) (d : Color) := ∀ v, HasColor d v → 0 ≤ form L v

theorem cutC {L : Hamilton} {a b : Bool} (h : ∀ c, AtColor L (a,b,c))
    {v : Bits → ℝ} (hm : Middle v) (ha : SignRule A a v) (hb : SignRule B b v) :
    0 ≤ form L v := by
  have he (c) := h c (project complement c v)
    ⟨hm.project complement_middle c,ha.keep CA c,hb.keep CB c,project_sign complement_twice c v⟩
  have z := project_sum L complement v
  rw [complement_form] at z
  linarith only [z,he false,he true]

theorem cutB {L : Hamilton} {a : Bool} (h : ∀ b c, AtColor L (a,b,c))
    {v : Bits → ℝ} (hm : Middle v) (ha : SignRule A a v) :
    0 ≤ form (L ++ rename bPin L) v := by
  have he (b) := cutC (h b) (hm.project (move_middle bPin) b) (ha.keep BA b)
    (project_sign B_twice b v)
  have hf := add_nonneg (he false) (he true)
  rw [project_sum,moved] at hf
  rw [form_append]
  exact nonneg_of_mul_nonneg_right hf (by norm_num)

theorem all_colors {L : Hamilton} (h : ∀ d, AtColor L d) : MiddlePos (evenForm L) := by
  intro v hm
  have he (a) := cutB (fun b c => h (a,b,c)) (hm.project (move_middle aPin) a)
    (project_sign A_twice a v)
  have hf := add_nonneg (he false) (he true)
  rw [project_sum,moved] at hf
  unfold evenForm
  rw [form_append]
  exact nonneg_of_mul_nonneg_right hf (by norm_num)

end Bilayer.Block
