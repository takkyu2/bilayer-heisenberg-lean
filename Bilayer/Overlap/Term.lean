module

public import Bilayer.Overlap.Zero

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

/-! # Integer data for the three possible matchings -/

structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def atPt (n k : ℕ) := wrap n (pt k)

inductive Term where
  | one (r : Row)
  | four (f : Four) (a b c : ℤ)

def Term.eval (n : ℕ) (z : ℝ) : Term → BellVec n
  | one r => (r.1:ℂ) • localVal n z r.2
  | four f a b c => (z:ℂ)^4 • joined (atPt n f.a) (atPt n f.b) (atPt n f.c) (atPt n f.d) a b c

/-! # Use a few integer Newton steps, with a checked exit -/

def rootStep (n x : ℕ) := (x + n/x)/2

def candidate (n : ℕ) :=
  let x := 2^((n.log2 + 2)/2)
  let a := rootStep n x
  let b := rootStep n a
  let c := rootStep n b
  let d := rootStep n c
  let e := rootStep n d
  let f := rootStep n e
  let g := rootStep n f
  min g (rootStep n g)

def shortRoot (n : ℕ) :=
  let x := candidate n
  if Nat.ble (x*x) n && Nat.ble (n+1) ((x+1)*(x+1)) then x else n.sqrt

theorem short_eq (n : ℕ) : shortRoot n = n.sqrt := by
  unfold shortRoot
  dsimp only
  split
  next h =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    exact Nat.eq_sqrt.mpr h
  rfl

def price (a b c : ℤ) := shortRoot ((quad a b c).natAbs / 3) + 1

theorem price_le (a b c : ℤ) : quad a b c ≤ 3 * (price a b c : ℤ)^2 := by
  have h : (quad a b c).natAbs / 3 < (price a b c)^2 := by
    rw [price,short_eq]
    exact Nat.lt_succ_sqrt' _
  have h₁ := (Nat.div_lt_iff_lt_mul (by decide : (0:ℕ) < 3)).mp h
  have h₂ : ((quad a b c).natAbs : ℤ) < (price a b c : ℤ)^2 * 3 := by exact_mod_cast h₁
  omega

def Term.fee (s : Units) (j : ℕ) : Term → ℕ
  | one r => Weighted.charge s j r
  | four _ a b c => Weighted.charge s j (price a b c,[(0,0),(0,0)])

theorem Term.bound (h : Domain s z t) (j : ℕ) (e : Term) :
    t^j * total (eval n z e) ≤ cash (fee s j e) := by
  cases e with
  | one r => exact charge_le h j r
  | four f a b c =>
    have ht := h.nonneg
    have h₀ := h.denom
    have hp := h.qpos
    have hu := unit_pos
    let p := price a b c
    have hr := safe_div (p * s.P^2 * s.N^j * unit) (s.D^j * s.Q^2)
      (by push_cast; positivity)
    push_cast only [Nat.cast_mul,Nat.cast_pow] at hr
    have hs := scaled_le (atPt n f.a) (atPt n f.b) (atPt n f.c) (atPt n f.d) z (price_le a b c)
    rw [h.val] at hs
    have hx := mul_le_mul (pow_le_pow_left₀ ht h.le j) hs (total_nonneg _)
      (pow_nonneg (ht.trans h.le) _)
    refine hx.trans ?_
    have he : s.limit^j * ((p:ℝ) * s.share^2) =
        ((p:ℝ)*s.P^2*s.N^j*unit / ((s.D:ℝ)^j*s.Q^2)) / unit := by
      unfold Units.limit Units.share
      rw [div_pow,div_pow]
      field_simp
    exact he.le.trans (div_le_div_of_nonneg_right hr hu.le)

end Bilayer.Triplet.Cluster.Diagram.Overlap
