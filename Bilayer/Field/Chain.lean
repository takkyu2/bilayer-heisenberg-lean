module

public import Bilayer.Field.Finite

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


/-- A bound on one open chain suffices. Neither the original side nor the
    test width has to be a power of two. -/
theorem chain [NeZero n] [NeZero m] {F : Half I X} {A B : Half I Y}
    {p : I → ℝ} {a : ℝ}
    (fc : Rayleigh (grow F n).core (n*a + ∑ i, p i^2))
    (fp : ∀ i, NormBound (F.port i) (p i)) (ha : Controlled p A) (hb : Controlled p B) :
    Rayleigh ((grow F m).strip A B) (m*a) := by
  obtain ⟨C,hC⟩ := tiles fc fp
  have h (ε : ℝ) (he : 0 < ε) : Rayleigh ((grow F m).strip A B) (m*a - ε) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((C + 134 * ∑ i, p i^2)/ε) (by norm_num : (1:ℝ) < 2)
    apply Film.iterate (k:=k) fp ha hb
    apply (hC (m*2^k)).mono
    push_cast
    linarith [(div_lt_iff₀ he).mp hk]
  intro v
  have ht : Tendsto (fun ε : ℝ => (m*a - ε)*(v ⬝ᵥ v)) (𝓝[>] (0:ℝ)) (𝓝 (m*a * (v ⬝ᵥ v))) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x:= (m:ℝ)*a)).sub hε).mul_const (v ⬝ᵥ v))
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε he => h ε he v)

end Bilayer.Field
