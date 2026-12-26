module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RailsFar0
public import Bilayer.Ladder.Data.RailsFar1
public import Bilayer.Ladder.Data.RailsEnds0
public import Bilayer.Ladder.Data.RailsEnds1
public import Bilayer.Ladder.Data.RailsEnds2
public import Bilayer.Ladder.Data.RailsEnds3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film Bilayer.Ladder Bilayer.Order Bilayer Filter

def minimums : Gains 2 where
  across s a _ := if s then
    (if a = 0 then ((6057232102/10^10)) else
      if a = 1 then ((2414051892/10^10)) else ((2407069497/10^10))) else
    (if a = 0 then ((6057269439/10^10)) else
      if a = 1 then ((2410121096/10^10)) else ((2411049709/10^10)))
  along s a i := if s then
    (if a = 0 then (if i = 0 then (5538679321/10^10) else (5544073011/10^10)) else
      if a = 1 then (if i = 0 then (1367261903/10^10) else (1363162093/10^10)) else (if i = 0 then (-1363792221/10^10) else (-1359687986/10^10))) else
    (if a = 0 then (if i = 0 then (7933667715/10^10) else (7944283399/10^10)) else
      if a = 1 then (if i = 0 then (4964635578/10^10) else (4971972501/10^10)) else (if i = 0 then (4962183914/10^10) else (4969498259/10^10)))
  outer s a b := if s then
    (if a = 0 then (if b then (2988255634/10^10) else (2993612988/10^10)) else
      if a = 1 then (if b then (1164998671/10^10) else (1164071977/10^10)) else (if b then (1136759523/10^10) else (1162741874/10^10))) else
    (if a = 0 then (if b then (2988202068/10^10) else (2993598265/10^10)) else
      if a = 1 then (if b then (1138301869/10^10) else (1164055255/10^10)) else (if b then (1163498170/10^10) else (1162414064/10^10)))

theorem scores_ok : Audit table (fun b => diagonal (probIn b)) (centerBit 2) plates minimums := by
  constructor
  · intro s a i
    cases s <;> fin_cases a <;> fin_cases i
    · exact bondv000
    · exact bondv010
    · exact bondv020
    · exact bondv100
    · exact bondv110
    · exact bondv120
  · intro s a i
    cases s <;> fin_cases a <;> fin_cases i
    · exact bondh000
    · exact bondh001
    · exact bondh010
    · exact bondh011
    · exact bondh020
    · exact bondh021
    · exact bondh100
    · exact bondh101
    · exact bondh110
    · exact bondh111
    · exact bondh120
    · exact bondh121
  · intro s a i
    cases s <;> fin_cases a <;> cases i
    · exact allowance00
    · exact allowance10
    · exact allowance01
    · exact allowance11
    · exact allowance02
    · exact allowance12
    · exact allowance20
    · exact allowance30
    · exact allowance21
    · exact allowance31
    · exact allowance22
    · exact allowance32

def long : Far 2 := fun s a i => if s then
    (if a = 0 then (if i = 0 then (6018284170/10^10) else (6021447670/10^10)) else
      if a = 1 then (if i = 0 then (2352799679/10^10) else (2359637992/10^10)) else (if i = 0 then (2349214865/10^10) else (2336844559/10^10))) else
    (if a = 0 then (if i = 0 then (6018406833/10^10) else (6021338610/10^10)) else
      if a = 1 then (if i = 0 then (2352286916/10^10) else (2339829438/10^10)) else (if i = 0 then (2349772695/10^10) else (2356550406/10^10)))

theorem long_ok : FarBound table (fun b => diagonal (probIn b)) long := by
  intro s a i
  cases s <;> fin_cases a <;> fin_cases i
  · exact bondf000
  · exact bondf001
  · exact bondf010
  · exact bondf011
  · exact bondf020
  · exact bondf021
  · exact bondf100
  · exact bondf101
  · exact bondf110
  · exact bondf111
  · exact bondf120
  · exact bondf121

theorem line {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u →
      53658568/10^8 + g*(22341400/10^8) < binding u := by
  apply income hg scores_ok long_ok table_ok
  norm_num [Ladder.combined,earning,minimums,long,Ladder.weight,Span,Fin.sum_univ_succ,Fintype.sum_bool,
    Axis,debit,amp,kept,tol]
  linarith

end SquareBand.Input.Rails
