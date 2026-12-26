module

public import Bilayer.Pole.Gram

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order

variable {n : ℕ} {k : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 600000

/-- Distances from the cut and along it. The first column is numbered zero. -/
abbrev CellIndex := ℕ × ℕ

def atColumn (d : Bool) (x y : Coord n) (l : Bool) : Vertex n :=
  if d then ((y,x),l) else ((x,y),l)

theorem atColumn_axis (d : Bool) (x y : Coord n) (l : Bool) :
    axis d (atColumn d x y l) = x := by cases d <;> rfl

theorem atColumn_flip (d : Bool) (x y : Coord n) (l : Bool) :
    flipSite (cut d 0) (atColumn d x y l) = atColumn d (-1-x) y (!l) := by
  cases d <;> simp [flipSite,cut,atColumn,flipPoint,turn]

theorem atColumn_basis (p : Mode n) (d : Bool) (x y : Coord n) (l : Bool) :
    basis p (atColumn d x y l) =
      (tau p.2 l : ℂ) * unitC (axis d p*x) * unitC (axis (!d) p*y) := by
  cases d <;> simp [basis,charC,atColumn,axis,unitC_add] <;> ring

def siteOf (n : ℕ) (d : Bool) (r : CellIndex) (m : Bool × Bool) : Vertex n :=
  atColumn d r.1 (if m.1 then -r.2 else r.2) m.2

def weightOf (s : Bool) (r : CellIndex) (m : Bool × Bool) : ℝ :=
  sublatticeSign s ^ (r.1+r.2) * tau s m.2 / 4

def pattern (n : ℕ) (d s : Bool) (r : ι → CellIndex) (f : ι → ℝ) :=
  imprints (fun i : ι × Bool × Bool => siteOf n d (r i.1) i.2)
    (fun i => f i.1 * weightOf s (r i.1) i.2)

theorem pattern_strip (d s : Bool) (r : ι → CellIndex) (f : ι → ℝ)
    (h : ∀ i, k ≤ (r i).1 ∧ (r i).1+k ≤ n) :
    InStrip d 0 k (pattern n d s r f) := by
  apply stationed
  rintro ⟨i,m⟩
  refine ⟨(r i).1,(h i).1,(h i).2,?_⟩
  simp only [siteOf,atColumn_axis,zero_add]

def rotor (d : Bool) (p : Mode n) : ℂ := (parityM p : ℂ) * unitC (axis d p)

theorem unit_power (x : Coord n) (k : ℕ) : unitC x ^ k = unitC (x*(k : Coord n)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,unitC_add]

theorem selector (s t : Bool) : (∑ l, (tau s l : ℂ) * tau t l) =
    if t = s then 2 else 0 := by
  cases s <;> cases t <;> norm_num [tau,sublatticeSign]

theorem flip_tau (s l : Bool) :
    tau s (!l) = -sublatticeSign s * tau s l := by
  cases s <;> cases l <;> norm_num [tau,sublatticeSign]

def response (p : Mode n) (d : Bool) (r : CellIndex) : ℂ :=
  rotor d p ^ r.1 * ((rotor (!d) p ^ r.2).re : ℂ)

theorem response_eq (p : Mode n) (d : Bool) (r : CellIndex) :
    response p d r = ((parityM p : ℂ) ^ (r.1+r.2)) *
      unitC (axis d p * (r.1 : Coord n)) * (cosC (axis (!d) p * (r.2 : Coord n)) : ℂ) := by
  simp only [response,rotor,mul_pow,unit_power,pow_add,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_mul,cosC]
  ring

theorem across_column (p : Mode n) (d : Bool) (r : CellIndex) (m : Bool × Bool) :
    -basis p (flipSite (cut d 0) (siteOf n d r m)) =
      conj (rotor d p) * conj (basis p (siteOf n d r (!m.1,m.2))) := by
  have h : (if !m.1 then -(r.2 : Coord n) else r.2) =
      -(if m.1 then -(r.2 : Coord n) else r.2) := by cases m.1 <;> simp
  simp only [siteOf,atColumn_flip,atColumn_basis,h,flip_tau,mul_add,mul_neg,mul_one,
    sub_eq_add_neg,unitC_add,unitC_neg,rotor,parityM,map_mul,starRingEnd_self_apply,
    Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_mul]
  ring

theorem mode_sum (p : Mode n) (d s : Bool) (r : CellIndex) :
    ∑ m, (weightOf s r m : ℂ) * basis p (siteOf n d r m) =
      if p.2 = s then response p d r else 0 := by
  have one_side (e : Bool) :
      ∑ l, (weightOf s r (e,l) : ℂ) * basis p (siteOf n d r (e,l)) =
        ((sublatticeSign s : ℂ) ^ (r.1+r.2)) * (if p.2 = s then 2 else 0) / 4 *
        unitC (axis d p * (r.1 : Coord n)) * unitC (axis (!d) p * (if e then -(r.2 : Coord n) else r.2)) := by
    rw [← selector s p.2]
    simp only [mul_sum,sum_div,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [siteOf,weightOf,atColumn_basis,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool,one_side,one_side]
  by_cases h : p.2 = s
  · subst s
    simp only [Bool.false_eq_true,↓reduceIte,mul_neg,unitC_neg,← mul_add,
      response_eq,parityM,cosC]
    rw [add_comm (conj _),Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  simp [h]

end Bilayer.Pole
