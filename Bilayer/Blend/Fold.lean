module

public import Bilayer.Blend.Inter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Compact Weighted Slices Overlap Stamp

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows} {R : ℕ → Rows}

/-! # One denominator for adjacent orders. Merging is exact for arbitrary row lists. -/

def combineRows (s : Units) (R : ℕ → Rows) : ℕ → Rows
  | 0 => R 0
  | j+1 => Compact.merge (Compact.scale s.D (combineRows s R j))
      (Compact.scale (s.N^(j+1) : ℕ) (R (j+1)))

theorem scaled (n : ℕ) (z : ℝ) (k : ℤ) (T : Rows) :
    value n z (Compact.scale k T) = (k:ℂ) • value n z T := by
  rw [value,table_scale,read_times]
  rfl

theorem combined (h : Domain s z t) (R : ℕ → Rows) (j : ℕ) :
    (↑(1/(s.D:ℝ)):ℂ)^j • value n z (combineRows s R j) = series n z s.limit R j := by
  have hp : (s.D:ℂ) ≠ 0 := by exact_mod_cast h.denom.ne'
  induction j with
  | zero => simp [combineRows,series]
  | succ j ih =>
    rw [combineRows,value_merge,value_append,scaled,scaled,smul_add,smul_smul,smul_smul]
    unfold series at *
    rw [Finset.sum_range_succ _ (j+1),← ih]
    unfold Units.limit
    push_cast
    congr 2
    · rw [pow_succ]
      field_simp
    · rw [div_pow]
      ring

def Charged (s : Units) (R : ℕ → Rows) (m f : ℕ) :=
  ∀ j ≤ m, grouped (Stamp.reduced s) j (combineRows s R j) ≤ f

theorem combined_bound (h : Domain s z t) (ht : 0 < s.limit)
    {f : ℕ} (hc : Charged s R m f) :
    total (series n z t R m) ≤ cash f := by
  refine interpolated h ht (fun j hj => ?_)
  rw [← combined h,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h.denom)]
  exact (grouped_bound (Stamp.reduced_domain h) _ _).trans (cash_mono (hc _ hj))

end Bilayer.Triplet.Cluster.Diagram.Blend
