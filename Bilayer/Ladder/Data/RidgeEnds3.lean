module

public import XXZ.FilmRate
public import Bilayer.Ladder.Data.RidgePayment30
public import Bilayer.Ladder.Data.RidgePayment31
public import Bilayer.Ladder.Data.RidgePayment32
public import Bilayer.Ladder.Data.RidgePayment33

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

theorem allowance30 :
    (2861078811/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) true 0 (pack30.approximate) (pack30.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed30 crossed33 uLen3 qShape30.1 (by rfl)
    pack30 rfl rfl pay30 pay33.1 (by norm_num)

theorem allowance31 :
    (1157259351/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) true 1 (pack31.approximate) (pack31.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed31 crossed33 uLen3 qShape31.1 (by rfl)
    pack31 rfl rfl pay31 pay33.2.1 (by norm_num)

theorem allowance32 :
    (1155877591/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) true 2 (pack32.approximate) (pack32.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed32 crossed33 uLen3 qShape32.1 (by rfl)
    pack32 rfl rfl pay32 pay33.2.2 (by norm_num)

end SquareBand.Input.Ridge
