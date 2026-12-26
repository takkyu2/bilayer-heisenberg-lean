module

public import XXZ.SheetData.PlaneLower

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand.Film

open SquareBand SquareBand.Strip SquareBand.Bath SquareBand.Reflection SquareBand.Film
open SquareBand.Strip.Lanes SquareBand.Strip.Test
open SquareBand.Input.Plane
open Matrix Finset
open scoped Kronecker
variable {n m k w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}


open SquareBand.Strip.Transfer

/-! # Single-site insertions in the isotropic two-row trial -/

theorem single_trace (s : Bool) (h : (ρ s).PosSemidef) (i : Fin w) :
    raw V ρ s (dot (0 : Fin 1) i 0) =
      Transfer.inner (send (V s) (hit 0 i (V s)) (ρ s)) 1 := by
  rw [raw,act_trace _ h,← trace_inner,send,trace_sum,← (Strip.singleton (Col w)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp only [act_dot,scheme_one,trigger,hit]
  rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 1048576

theorem sampled (s : Bool) (i : Fin 2) :
    (6786/10000:ℝ) ≤ raw table (fun b => diagonal (probIn b)) s (dot (0 : Fin 1) i 0) := by
  rw [single_trace _ (table_ok.prior s).2]
  cases s <;> fin_cases i
  · exact Reading.bound (i:=254031207616994108925607631014797710434021534597120)
      readAh000 exitOk.read (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
  · exact Reading.bound (i:=253927269290278237029406726652906518021248963837952)
      readAh001 exitOk.read (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
  · exact Reading.bound (i:=254031219814432464025238195242663664313979606401024)
      readAh100 exitOk.read (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)
  · exact Reading.bound (i:=253927116503392643738726198107678959993015341416448)
      readAh101 exitOk.read (by decide) (by decide) (by decide) (by decide +kernel) (by norm_num)

end Bilayer.Field
