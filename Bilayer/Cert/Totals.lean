module

public import Bilayer.Cert.Caps
public import Bilayer.Order.Root

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


/-! # Kernel arithmetic for exact polynomial grid moments -/

def fastBin : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*(2*n+1)*fastBin n / (n+1)

theorem fastBin_eq (n : ℕ) : fastBin n = n.centralBinom := by
  induction n with
  | zero => simp [fastBin]
  | succ n ih =>
    rw [fastBin,ih,← Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (by omega)]

def walks (m : ℕ) := if m%2 = 0 then (fastBin (m/2))^2 else 0

theorem walks_eq (m : ℕ) : walks m = walkNum m := by
  unfold walks walkNum
  split
  · rename_i h
    rw [fastBin_eq,Nat.centralBinom_eq_two_mul_choose,show 2*(m/2) = m by omega]
  rfl

def raw : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, a::p => a * walks j * 4^(p.length+1) + raw (j+1) p

def integral (j : ℕ) (p : List ℤ) := (raw j p:ℝ) / 4^(j+p.length)

theorem integral_cons (a : ℤ) (p : List ℤ) (j : ℕ) :
    integral j (a::p) = a * walkMoment j + integral (j+1) p := by
  rw [integral,integral,raw,walks_eq,walkMoment,List.length_cons,
    show j+1+p.length = j+(p.length+1) by omega,pow_add (4:ℝ) j (p.length+1)]
  push_cast
  field_simp

theorem sign_gamma {s : ℝ} (hs : s = 1 ∨ s = -1) (hj : j < side n) :
    ∑ k : Rung n, (s * gamma k)^j = grid n * walkMoment j := by
  simp only [mul_pow,← mul_sum,sum_walk hj]
  rcases hs with rfl | rfl
  · simp
  by_cases he : j%2 = 0
  · rw [show (-1:ℝ)^j = 1 from Even.neg_one_pow (Nat.even_iff.mpr he),one_mul]
  simp [walkMoment,walkNum,he]

theorem horner_sum (p : List ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hj : j+p.length < side n) :
    (∑ k : Rung n, (s * gamma k)^j * horner (s * gamma k) p) = grid n * integral j p := by
  induction p generalizing j with
  | nil => simp [horner,integral,raw]
  | cons a p ih =>
    rw [List.length_cons] at hj
    have he (z : ℝ) : z^j * horner z (a::p) = z^j * a + z^(j+1) * horner z p := by
      rw [horner,mul_add,← mul_assoc,pow_succ]
    simp only [he,sum_add_distrib,← sum_mul]
    rw [sign_gamma hs (by omega),ih (j:=j+1) (by omega),integral_cons]
    ring

theorem poly_total (p : List ℤ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hj : p.length < side n) :
    (∑ k : Rung n, poly p (s * gamma k)) = grid n * (integral 0 p / unit) := by
  have h := horner_sum (j:=0) p hs (by omega : 0+p.length < side n)
  simp only [pow_zero,one_mul] at h
  simp only [poly,← sum_div,h,mul_div_assoc]

theorem poly_plain (p : List ℤ) (hj : p.length < side n) :
    (∑ k : Rung n, poly p (gamma k)) = grid n * (integral 0 p / unit) := by
  simpa using poly_total p (s:=1) (.inl rfl) hj

theorem poly_linear (p : List ℤ) (hj : 1+p.length < side n) :
    (∑ k : Rung n, (1+gamma k) * poly p (gamma k)) =
      grid n * ((integral 0 p + integral 1 p) / unit) := by
  have h := horner_sum p (s:=1) (.inl rfl) hj
  simp only [one_mul,pow_one] at h
  simp only [add_mul,one_mul,sum_add_distrib,poly_plain p (by omega : p.length < side n)]
  simp only [poly,← mul_div_assoc,← sum_div,h]
  ring

end Bilayer.Cert
