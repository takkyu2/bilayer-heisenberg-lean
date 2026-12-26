module

public import Bilayer.Blend.Fold

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {R : ℕ → Rows}

/-! # Separate short words from an Abel sum

The discarded rows are charged immediately. The retained rows can
still cancel rows of the following order. -/

def splitCheck (s : Units) (j : ℕ) (T U : Rows) (a : ℕ) : Bool :=
  let p := T.partition (fun e => Nat.ble e.2.length 2)
  eqRows p.1 U && Nat.ble (Weighted.amount (Stamp.reduced s) j p.2) a

def Billed (s : Units) (R : ℕ → Rows) (m f : ℕ) : Prop :=
  ∀ j ≤ m, ∀ {n : ℕ} {z t : ℝ}, Domain s z t →
    total (series n z s.limit R j) ≤ cash f

theorem single_bound (h : Domain s z t) {f : ℕ}
    (hf : grouped (Stamp.reduced s) j (combineRows s R j) ≤ f) :
    total (series n z s.limit R j) ≤ cash f := by
  rw [← combined h,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h.denom)]
  exact (grouped_bound (Stamp.reduced_domain h) _ _).trans (cash_mono hf)

theorem billed_of_charged {f : ℕ} (hp : Charged s R m f) : Billed s R m f :=
  fun j hj _ _ _ h => single_bound h (hp j hj)

theorem separate (h : Domain s z t) {a : ℕ}
    (hp : splitCheck s j (combineRows s R j) U a = true) :
    ∃ W : BellVec n, total W ≤ cash a ∧ series n z s.limit R j =
      W + (↑(1/(s.D:ℝ)):ℂ)^j • value n z U := by
  let T := combineRows s R j
  let p := fun (e : Row) => Nat.ble e.2.length 2
  let X := T.filter (fun e => !p e)
  simp only [splitCheck,List.partition_eq_filter_filter,Bool.and_eq_true,eqRows_iff,
    Nat.ble_eq] at hp
  refine ⟨(↑(1/(s.D:ℝ)):ℂ)^j • value n z X,?_,?_⟩
  · rw [total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr h.denom)]
    exact (amount_le (Stamp.reduced_domain h) j X).trans (cash_mono hp.2)
  · have hv := value_perm (List.filter_append_perm p T) n z
    rw [value_append] at hv
    rw [← combined h,← hp.1,← smul_add,add_comm]
    exact congrArg _ hv.symm
end Bilayer.Triplet.Cluster.Diagram.Blend
