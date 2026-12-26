module

public import Bilayer.Signal.Totals
public import Bilayer.Dynamic.Tables

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Combining the moment tables, including the powers of four -/

def lookup : ℕ → ℕ → Bool → Lin
  | 0,0,false => Lin.r000
  | 0,0,true => Lin.r001
  | 0,1,false => Lin.r010
  | 0,1,true => Lin.r011
  | 0,2,false => Lin.r020
  | 0,2,true => Lin.r021
  | 0,3,false => Lin.r030
  | 0,3,true => Lin.r031
  | 0,4,false => Lin.r040
  | 0,4,true => Lin.r041
  | 2,0,false => Lin.r200
  | 2,0,true => Lin.r201
  | 2,1,false => Lin.r210
  | 2,1,true => Lin.r211
  | 2,2,false => Lin.r220
  | 2,2,true => Lin.r221
  | 3,0,false => Lin.r300
  | 3,0,true => Lin.r301
  | 3,1,false => Lin.r310
  | 3,1,true => Lin.r311
  | 3,2,false => Lin.r320
  | 3,2,true => Lin.r321
  | k,m,b => Lin.row k m b

theorem lookup_eq (k m : ℕ) (b : Bool) : lookup k m b = Lin.row k m b := by
  unfold lookup
  split
  · exact Lin.table000.symm
  · exact Lin.table001.symm
  · exact Lin.table010.symm
  · exact Lin.table011.symm
  · exact Lin.table020.symm
  · exact Lin.table021.symm
  · exact Lin.table030.symm
  · exact Lin.table031.symm
  · exact Lin.table040.symm
  · exact Lin.table041.symm
  · exact Lin.table200.symm
  · exact Lin.table201.symm
  · exact Lin.table210.symm
  · exact Lin.table211.symm
  · exact Lin.table220.symm
  · exact Lin.table221.symm
  · exact Lin.table300.symm
  · exact Lin.table301.symm
  · exact Lin.table310.symm
  · exact Lin.table311.symm
  · exact Lin.table320.symm
  · exact Lin.table321.symm
  · rfl

def applyBand (k : ℕ) : ℕ → Band → Lin
  | _, [] => []
  | m, h::p => Lin.mul h.1 (lookup k m false) ++ Lin.mul h.2 (lookup k m true) ++
      applyBand k (m+1) p

def moments (q : Weights) : Lin :=
  Lin.compact (Lin.diff (applyBand 0 0 q.w ++ applyBand 2 0 q.v) (applyBand 3 0 q.b))

def fits (q : Weights) : Prop := q.w.length ≤ 5 ∧ q.v.length ≤ 5 ∧ q.b.length ≤ 5
instance (q : Weights) : Decidable (fits q) := by unfold fits; infer_instance

variable {u : Wave (box n g)} (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu

theorem band_val {k : ℕ} (hk : k=0 ∨ k=2 ∨ k=3) (m : ℕ) (B : Band)
    (hm : m+B.length ≤ 5) :
    Lin.val u (applyBand k m B) = 𝔼 p,
      (4*zeta p)^m * amplitude (zeta p) (parityM p) B * Dynamic.spectrum u p k := by
  induction B generalizing m with
  | nil => simp [applyBand,amplitude]
  | cons h B ih =>
    rw [List.length_cons] at hm
    have h' : m ≤ 4 := by omega
    simp only [applyBand,Lin.val_append,Lin.val_mul,lookup_eq,Lin.row_val hn hg hu hk h',
      ih (m+1) (by omega),mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    simp only [symbol,ite_true,Bool.false_eq_true,ite_false,amplitude,pow_succ]
    ring

theorem moments_val {q : Weights} (h : fits q) :
    Lin.val u (moments q) = 𝔼 p, value q u p := by
  rw [moments,Lin.val_compact,Lin.val_diff,Lin.val_append,
    band_val hn hg hu (.inl rfl) _ _ (by simpa using h.1),
    band_val hn hg hu (.inr (.inl rfl)) _ _ (by simpa using h.2.1),
    band_val hn hg hu (.inr (.inr rfl)) _ _ (by simpa using h.2.2)]
  simp only [value,expect_sub_distrib,expect_add_distrib,pow_zero,one_mul]

end Bilayer.Signal
