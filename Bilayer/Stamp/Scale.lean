module

public import Bilayer.Stamp.Part

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

/-! # Prefixes with an integer common denominator -/

def stepRows (s : Weighted.Units) (j : ℕ) (A B : Rows) :=
  Compact.scale s.D A ++ Compact.scale (s.N^j : ℕ) B

def prefixRows (s : Weighted.Units) (V : Plan) : ℕ → Rows
  | 0 => layerRows 0 V
  | j+1 => stepRows s (j+1) (prefixRows s V j) (layerRows (j+1) V)

def reduced (s : Weighted.Units) : Weighted.Units := ⟨s.P,s.Q,1,s.D⟩

theorem reduced_domain (h : Domain s z t) :
    Domain (reduced s) z (1/(s.D:ℝ)) := by
  have hp := h.denom
  exact ⟨h.pos,h.val,h.p,h.qpos,h.denom,by positivity,by simp [Weighted.Units.limit,reduced]⟩

theorem prefix_eq (h : Domain s z t) (α : Cell → R) (V : Plan) (j : ℕ) :
    (↑(1/(s.D:ℝ)):ℂ)^j • amountAt α z (prefixRows s V j) =
      atMost α z s.limit V j := by
  have hp : (s.D:ℂ) ≠ 0 := by exact_mod_cast h.denom.ne'
  induction j with
  | zero => simp [prefixRows,atMost_zero]
  | succ j ih =>
    rw [prefixRows,stepRows,amountAt_append,amountAt_scale,amountAt_scale,smul_add,smul_smul,
      smul_smul,← sub_add_cancel (atMost α z s.limit V (j+1)) (atMost α z s.limit V j),
      atMost_step,← ih,add_comm]
    push_cast
    unfold Weighted.Units.limit
    push_cast
    congr 2
    · rw [div_pow]; ring
    rw [pow_succ]
    field_simp

theorem prefix_sum (h : Domain s z t) (α : Cell → R) (V : Plan) (j : ℕ) :
    (↑(1/(s.D:ℝ)):ℂ)^j • sumAt α z (mergeTerms (gathered (prefixRows s V j))) =
      atMost α z s.limit V j := by
  rw [merged,amountAt_gathered,prefix_eq h]
end Bilayer.Triplet.Cluster.Stamp
