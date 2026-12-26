module

public import XXZ.FilmRate
public import Bilayer.Ladder.Data.RidgePayment20
public import Bilayer.Ladder.Data.RidgePayment21
public import Bilayer.Ladder.Data.RidgePayment22
public import Bilayer.Ladder.Data.RidgePayment23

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

theorem allowance20 :
    (2868666056/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) false 0 (pack20.approximate) (pack20.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed20 crossed23 uLen2 qShape20.1 (by rfl)
    pack20 rfl rfl pay20 pay23.1 (by norm_num)

theorem allowance21 :
    (1157458996/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) false 1 (pack21.approximate) (pack21.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed21 crossed23 uLen2 qShape21.1 (by rfl)
    pack21 rfl rfl pay21 pay23.2.1 (by norm_num)

theorem allowance22 :
    (1155043600/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 2) false 2 (pack22.approximate) (pack22.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed22 crossed23 uLen2 qShape22.1 (by rfl)
    pack22 rfl rfl pay22 pay23.2.2 (by norm_num)

end SquareBand.Input.Ridge
