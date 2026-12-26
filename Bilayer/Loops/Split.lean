module

public import Bilayer.Loops.Sum
public import Bilayer.Blend.Step

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

open Blend

variable {j m : ℕ} {s : Units} {c : Chart} {g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {C : ℕ → Rows}

/-! # Use the loop sum on the high multiplicity part. -/

def splitCheck (s : Units) (j : ℕ) (T U : Rows) (a : ℕ) : Bool :=
  let p := T.partition (fun e => Nat.ble e.2.length 2)
  eqRows p.1 U && Nat.ble (Loops.amount (Stamp.reduced s) j p.2) a

theorem separate (h : Domain s z t) {a : ℕ}
    (hp : splitCheck s j (combineRows s C j) U a = true) :
    ∃ W : BellVec n, total W ≤ cash a ∧ series n z s.limit C j =
      W + (↑(1/(s.D:ℝ)):ℂ)^j • value n z U := by
  let T := combineRows s C j
  let p := fun (e : Row) => Nat.ble e.2.length 2
  let X := T.filter (fun e => !p e)
  simp only [splitCheck,List.partition_eq_filter_filter,Bool.and_eq_true,eqRows_iff,
    Nat.ble_eq] at hp
  refine ⟨(↑(1/(s.D:ℝ)):ℂ)^j • value n z X,?_,?_⟩
  · rw [total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr h.denom)]
    exact (Loops.amount_le (Stamp.reduced_domain h) j X).trans (cash_mono hp.2)
  · have hv := value_perm (List.filter_append_perm p T) n z
    rw [value_append] at hv
    rw [← Blend.combined h,← hp.1,← smul_add,add_comm]
    exact congrArg _ hv.symm

theorem pair_bound (h : Domain s z t) {a f : ℕ}
    (hp : splitCheck s j (combineRows s C j) U a = true)
    (hu : a + Weighted.amount (Stamp.reduced s) j U ≤ f)
    (hv : a + grouped (Stamp.reduced s) (j+1) (Blend.carry s j U (C (j+1))) ≤ f) :
    total (series n z s.limit C j) ≤ cash f ∧
    total (series n z s.limit C (j+1)) ≤ cash f := by
  obtain ⟨W,hW,he⟩ := separate (n:=n) h hp
  have hw : series n z s.limit C (j+1) =
      W + (↑(1/(s.D:ℝ)):ℂ)^(j+1) • value n z (Blend.carry s j U (C (j+1))) := by
    rw [Blend.carry_eq h,← add_assoc,← he]
    exact Finset.sum_range_succ _ (j+1)
  rw [he,hw]
  have ha (r : ℕ) (Y : Rows) (b : ℕ)
      (hy : (1/(s.D:ℝ))^r * total (value n z Y) ≤ cash b) (hb : a + b ≤ f) :
      total (W + (↑(1/(s.D:ℝ)):ℂ)^r • value n z Y) ≤ cash f := by
    apply (total_add _ _).trans
    apply le_trans _ (cash_mono hb)
    rw [cash_add,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr h.denom)]
    exact add_le_add hW hy
  exact ⟨ha _ _ _ (Weighted.amount_le (Stamp.reduced_domain h) j U) hu,
    ha _ _ _ (grouped_bound (Stamp.reduced_domain h) (j+1) _) hv⟩

end Bilayer.Triplet.Cluster.Diagram.Loops
