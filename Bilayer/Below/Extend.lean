module

public import Bilayer.Loops.Split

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

/-! Separate the three-pair contribution only once. Its norm is paid in
all later partial sums. Two-pair terms are kept signed for three more steps. -/

variable {A : ℕ → Rows} {f a b : ℕ}

theorem series_agrees (h : ∀ r ≤ j, A r = C r) :
    series n z t A j = series n z t C j := by
  apply Finset.sum_congr rfl
  intro r hr
  rw [h r (Nat.le_of_lt_succ (mem_range.mp hr))]

def carry7 (s : Units) (C : ℕ → Rows) (U : Rows) :=
  Blend.carry s 6 U (C 7)
def carry8 (s : Units) (C : ℕ → Rows) (U T : Rows) :=
  Blend.carry s 7 (carry7 s C U) T
def carry9 (s : Units) (C : ℕ → Rows) (U T V : Rows) :=
  Blend.carry s 8 (carry8 s C U T) V

theorem step_eq (h : Domain s z t) {W : BellVec n}
    (he : series n z s.limit C j = W + (↑(1/(s.D:ℝ)):ℂ)^j • value n z U) :
    series n z s.limit C (j+1) =
      W + (↑(1/(s.D:ℝ)):ℂ)^(j+1) • value n z (Blend.carry s j U (C (j+1))) := by
  rw [Blend.carry_eq h,← add_assoc,← he]
  exact Finset.sum_range_succ _ (j+1)

theorem step_bound (h : Domain s z t) {W : BellVec n} (hw : total W ≤ cash a)
    (he : series n z s.limit C j = W + (↑(1/(s.D:ℝ)):ℂ)^j • value n z U)
    (hb : a + grouped (Stamp.reduced s) j U ≤ f) :
    total (series n z s.limit C j) ≤ cash f := by
  rw [he]
  apply (total_add _ _).trans
  apply le_trans _ (cash_mono hb)
  rw [cash_add,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h.denom)]
  exact add_le_add hw (grouped_bound (Stamp.reduced_domain h) j U)

theorem through_nine (same : ∀ j ≤ 7, A j = C j) (h₇ : Billed s C 7 b) (hf : b ≤ f)
    (hp : splitCheck s 6 (combineRows s C 6) U a = true)
    (h₈ : a + grouped (Stamp.reduced s) 8 (carry8 s C U (A 8)) ≤ f)
    (h₉ : a + grouped (Stamp.reduced s) 9 (carry9 s C U (A 8) (A 9)) ≤ f) :
    Billed s A 9 f := by
  intro j hj n z t h
  rcases le_or_gt j 7 with hj'|hj'
  · rw [series_agrees (fun r hr => same r (hr.trans hj'))]
    exact (h₇ j hj' h).trans (cash_mono hf)
  obtain ⟨W,hw,he⟩ := separate (n:=n) h hp
  have h7 := step_eq h he
  rw [← series_agrees same] at h7
  have h8 := step_eq h h7
  have h9 := step_eq h h8
  interval_cases j
  · exact step_bound h hw h8 h₈
  · exact step_bound h hw h9 h₉

end Bilayer.Triplet.Cluster.Diagram.Loops
