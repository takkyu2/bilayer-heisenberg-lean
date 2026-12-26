module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Data.RidgeFar0
public import Bilayer.Ladder.Data.RidgeFar1
public import Bilayer.Ladder.Data.RidgeEnds0
public import Bilayer.Ladder.Data.RidgeEnds1
public import Bilayer.Ladder.Data.RidgeEnds2
public import Bilayer.Ladder.Data.RidgeEnds3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film Bilayer.Ladder Bilayer.Order Bilayer Filter

def minimums : Gains 2 where
  across s a _ := if s then
    (if a = 0 then ((5795745521/10^10)) else
      if a = 1 then ((2403610925/10^10)) else ((2400763108/10^10))) else
    (if a = 0 then ((5795745360/10^10)) else
      if a = 1 then ((2403484955/10^10)) else ((2400889114/10^10)))
  along s a i := if s then
    (if a = 0 then (if i = 0 then (5297025678/10^10) else (5282189776/10^10)) else
      if a = 1 then (if i = 0 then (1423293813/10^10) else (1421418253/10^10)) else (if i = 0 then (-1420187058/10^10) else (-1418320278/10^10))) else
    (if a = 0 then (if i = 0 then (7961534364/10^10) else (7961311341/10^10)) else
      if a = 1 then (if i = 0 then (5242476987/10^10) else (5257646527/10^10)) else (if i = 0 then (5240294411/10^10) else (5255477003/10^10)))
  outer s a b := if s then
    (if a = 0 then (if b then (2861078811/10^10) else (2868666056/10^10)) else
      if a = 1 then (if b then (1157259351/10^10) else (1157458996/10^10)) else (if b then (1155877591/10^10) else (1155043600/10^10))) else
    (if a = 0 then (if b then (2861078812/10^10) else (2868665043/10^10)) else
      if a = 1 then (if b then (1157244735/10^10) else (1156415264/10^10)) else (if b then (1155892232/10^10) else (1156088454/10^10)))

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
    (if a = 0 then (if i = 0 then (5769361395/10^10) else (5756430972/10^10)) else
      if a = 1 then (if i = 0 then (2350006202/10^10) else (2351258824/10^10)) else (if i = 0 then (2346660642/10^10) else (2348495738/10^10))) else
    (if a = 0 then (if i = 0 then (5769360931/10^10) else (5756430943/10^10)) else
      if a = 1 then (if i = 0 then (2349400633/10^10) else (2351228051/10^10)) else (if i = 0 then (2347266818/10^10) else (2348526583/10^10)))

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
      52347142/10^8 + g*(23074212/10^8) < binding u := by
  apply income hg scores_ok long_ok table_ok
  norm_num [Ladder.combined,earning,minimums,long,Ladder.weight,Span,Fin.sum_univ_succ,Fintype.sum_bool,
    Axis,debit,amp,kept,tol]
  linarith

end SquareBand.Input.Ridge
