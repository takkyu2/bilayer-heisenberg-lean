module

public import Bilayer.Geometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


/-! # Exact Fourier transform on cells with a two-colour index

A mode p=(k,b) has physical layer parity s=(-1)^b after staggering.
With the checkerboard labelling, both planar cosines acquire a factor s. -/

abbrev Mode (n : ℕ) := Rung n × Bool

def unitC (r : Coord n) : ℂ := ZMod.stdAddChar r
def cosC (r : Coord n) := (unitC r).re
def charC (k x : Rung n) : ℂ := unitC (k.1 * x.1 + k.2 * x.2)
def gamma (k : Rung n) := (cosC k.1 + cosC k.2)/2
def parityM (p : Mode n) := sublatticeSign p.2
def zeta (p : Mode n) := parityM p * gamma p.1
def yVal (p : Mode n) := 4 * zeta p + parityM p
def lambda (g : ℝ) (p : Mode n) := 4 - 4 * zeta p + g * (1-parityM p)
def tau (b l : Bool) : ℝ := if l then -sublatticeSign b else 1
def basis (p i : Mode n) := (tau p.2 i.2 : ℂ) * charC p.1 i.1
def ar (p i : Mode n) := (basis p i).re
def ai (p i : Mode n) := (basis p i).im

@[simp] theorem unitC_zero : unitC (0 : Coord n) = 1 :=
  AddChar.map_zero_eq_one _

theorem unitC_add (x y : Coord n) : unitC (x+y) = unitC x * unitC y :=
  AddChar.map_add_eq_mul _ _ _

theorem unitC_neg (x : Coord n) : unitC (-x) = conj (unitC x) :=
  AddChar.map_neg_eq_conj _ _

theorem unitC_norm (x : Coord n) : ‖unitC x‖ = 1 :=
  Circle.norm_coe _

theorem cosC_bound (x : Coord n) : |cosC x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (unitC_norm _)

@[simp] theorem cosC_zero : cosC (0 : Coord n) = 1 := by simp [cosC]
@[simp] theorem cosC_neg (x : Coord n) : cosC (-x) = cosC x := by simp [cosC,unitC_neg]

theorem cosC_eq_one (x : Coord n) : cosC x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ cosC_zero⟩
  apply ZMod.injective_stdAddChar
  change unitC x = unitC 0
  have h₀ := unitC_norm x
  have h₁ := Complex.sq_norm (unitC x)
  rw [h₀,Complex.normSq_apply,show (unitC x).re = 1 from h] at h₁
  rw [unitC_zero]
  exact Complex.ext h (by rw [Complex.one_im]; nlinarith)

theorem gamma_bound (k : Rung n) : |gamma k| ≤ 1 := by
  unfold gamma
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (cosC_bound k.1)).1,(abs_le.mp (cosC_bound k.1)).2,
    (abs_le.mp (cosC_bound k.2)).1,(abs_le.mp (cosC_bound k.2)).2]

theorem gamma_lt {k : Rung n} (h : k ≠ 0) : gamma k < 1 := by
  by_contra! h'
  unfold gamma at h'
  have h₁ := (abs_le.mp (cosC_bound k.1)).2
  have h₂ := (abs_le.mp (cosC_bound k.2)).2
  exact h (Prod.ext ((cosC_eq_one _).mp (by linarith)) ((cosC_eq_one _).mp (by linarith)))

theorem zeta_bound (p : Mode n) : |zeta p| ≤ 1 := by
  rw [zeta,abs_mul,show |parityM p| = 1 by cases p with | mk k b => cases b <;>
    norm_num [parityM,sublatticeSign],one_mul]
  exact gamma_bound _

theorem charC_add (k x y : Rung n) : charC k (x+y) = charC k x * charC k y := by
  simp only [charC,Prod.fst_add,Prod.snd_add,mul_add,unitC_add]
  ring

theorem charC_neg (k x : Rung n) : charC k (-x) = conj (charC k x) := by
  simp only [charC,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add,unitC_neg]

theorem charC_sub (k x y : Rung n) : charC k (x-y) = charC k x * conj (charC k y) := by
  rw [sub_eq_add_neg,charC_add,charC_neg]

theorem charC_norm (k x : Rung n) : ‖charC k x‖ = 1 := unitC_norm _

@[simp] theorem charC_zero (k : Rung n) : charC k 0 = 1 := by simp [charC]
@[simp] theorem zero_charC (x : Rung n) : charC 0 x = 1 := by simp [charC]
@[simp] theorem charC_ex (k : Rung n) : charC k (ex n) = unitC k.1 := by simp [charC,ex,wrap]
@[simp] theorem charC_ey (k : Rung n) : charC k (ey n) = unitC k.2 := by simp [charC,ey,wrap]

theorem sum_charC (x : Rung n) :
    ∑ k : Rung n, charC k x = if x = 0 then (Fintype.card (Rung n) : ℂ) else 0 := by
  have h (y : Coord n) :
      ∑ k : Coord n, unitC (k * y) = if y = 0 then (Fintype.card (Coord n) : ℂ) else 0 :=
    by simpa only [unitC,Nat.cast_ite,Nat.cast_zero] using
      AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar (side n))
  rw [Fintype.sum_prod_type]
  simp only [charC,unitC_add,← mul_sum,← sum_mul,h,Fintype.card_prod,Nat.cast_mul]
  simp only [show x = 0 ↔ x.1 = 0 ∧ x.2 = 0 from Prod.ext_iff,ite_mul,mul_ite,ite_and,zero_mul,mul_zero]
  split_ifs <;> rfl

theorem tau_orth (a b : Bool) :
    ∑ s : Bool, (tau s a : ℂ) * tau s b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [tau,sublatticeSign]

theorem basis_norm (p i : Mode n) : ar p i^2 + ai p i^2 = 1 := by
  have ht : |tau p.2 i.2| = 1 := by
    rcases p with ⟨_,_|_⟩ <;> rcases i with ⟨_,_|_⟩ <;> norm_num [tau,sublatticeSign]
  unfold ar ai
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,basis,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,ht,charC_norm]
  norm_num

theorem basis_orth (i j : Mode n) :
    (∑ p, (ar p i * ar p j + ai p i * ai p j)) =
      if i = j then (Fintype.card (Mode n) : ℝ) else 0 := by
  have he (p : Mode n) : ar p i * ar p j + ai p i * ai p j =
      (((tau p.2 i.2 : ℂ) * tau p.2 j.2) * charC p.1 (i.1 - j.1)).re := by
    rw [charC_sub,mul_mul_mul_comm,← Complex.conj_ofReal (tau p.2 j.2),← map_mul]
    change _ = (basis p i * conj (basis p j)).re
    simp [ar,ai]
  simp_rw [he]
  rw [← Complex.re_sum,Fintype.sum_prod_type]
  simp only [← sum_mul,tau_orth,← mul_sum,sum_charC,sub_eq_zero,Mode,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  by_cases h : i.1 = j.1 <;> by_cases h' : i.2 = j.2 <;>
    simp [show i = j ↔ i.1 = j.1 ∧ i.2 = j.2 from Prod.ext_iff,h,h']
  ring

end Bilayer.Order
