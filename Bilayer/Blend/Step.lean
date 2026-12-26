module

public import Bilayer.Blend.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {R : ℕ → Rows}


def carry (s : Units) (j : ℕ) (U T : Rows) :=
  Compact.merge (Compact.scale s.D U) (Compact.scale (s.N^(j+1) : ℕ) T)

theorem carry_eq (h : Domain s z t) (j : ℕ) (U T : Rows) :
    (↑(1/(s.D:ℝ)):ℂ)^(j+1) • value n z (carry s j U T) =
    (↑(1/(s.D:ℝ)):ℂ)^j • value n z U + (s.limit:ℂ)^(j+1) • value n z T := by
  have hp : (s.D:ℂ) ≠ 0 := by exact_mod_cast h.denom.ne'
  rw [carry,value_merge,value_append,scaled,scaled,smul_add,smul_smul,smul_smul]
  unfold Units.limit
  push_cast
  congr 2
  · rw [pow_succ]
    field_simp
  · rw [div_pow]
    ring

theorem pair_bound (h : Domain s z t) {a f : ℕ}
    (hp : splitCheck s j (combineRows s R j) U a = true)
    (hu : a + Weighted.amount (Stamp.reduced s) j U ≤ f)
    (hv : a + grouped (Stamp.reduced s) (j+1) (carry s j U (R (j+1))) ≤ f) :
    total (series n z s.limit R j) ≤ cash f ∧
    total (series n z s.limit R (j+1)) ≤ cash f := by
  obtain ⟨W,hW,he⟩ := separate (n:=n) h hp
  have hw : series n z s.limit R (j+1) =
      W + (↑(1/(s.D:ℝ)):ℂ)^(j+1) • value n z (carry s j U (R (j+1))) := by
    rw [carry_eq h,← add_assoc,← he]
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
  exact ⟨ha _ _ _ (amount_le (Stamp.reduced_domain h) j U) hu,
    ha _ _ _ (grouped_bound (Stamp.reduced_domain h) (j+1) _) hv⟩
end Bilayer.Triplet.Cluster.Diagram.Blend
