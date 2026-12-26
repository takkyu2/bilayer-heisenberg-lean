module

public import XXZ.FilmRate
public import Bilayer.Ladder.Data.RidgePayment10
public import Bilayer.Ladder.Data.RidgePayment11
public import Bilayer.Ladder.Data.RidgePayment12
public import Bilayer.Ladder.Data.RidgePayment13

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film
set_option exponentiation.threshold 1024

theorem allowance10 :
    (2861078812/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 2) true 0 (pack10.approximate) (pack10.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed10 crossed13 uLen1 qShape10.1 (by rfl)
    pack10 rfl rfl pay10 pay13.1 (by norm_num)

theorem allowance11 :
    (1157244735/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 2) true 1 (pack11.approximate) (pack11.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed11 crossed13 uLen1 qShape11.1 (by rfl)
    pack11 rfl rfl pay11 pay13.2.1 (by norm_num)

theorem allowance12 :
    (1155892232/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 2) true 2 (pack12.approximate) (pack12.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed12 crossed13 uLen1 qShape12.1 (by rfl)
    pack12 rfl rfl pay12 pay13.2.2 (by norm_num)

end SquareBand.Input.Ridge
