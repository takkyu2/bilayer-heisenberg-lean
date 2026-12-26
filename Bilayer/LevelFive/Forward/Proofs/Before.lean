module

public import Bilayer.LevelFive.Forward.Proofs.Convert

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem chainInput {α : Type} {A B C D : List α} {f : α → α}
    (h : A.map f = B) (k : C.map f = D) : (A ++ C).map f = B ++ D := by
  rw [List.map_append,h,k]

theorem rowPart0 : Contour.Forward.part0.map (adjust convert) = part0 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart300 : Contour.Forward.part300.map (adjust convert) = part300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart600 : Contour.Forward.part600.map (adjust convert) = part600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart900 : Contour.Forward.part900.map (adjust convert) = part900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart1200 : Contour.Forward.part1200.map (adjust convert) = part1200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart1500 : Contour.Forward.part1500.map (adjust convert) = part1500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart1800 : Contour.Forward.part1800.map (adjust convert) = part1800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart2100 : Contour.Forward.part2100.map (adjust convert) = part2100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart2400 : Contour.Forward.part2400.map (adjust convert) = part2400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart2700 : Contour.Forward.part2700.map (adjust convert) = part2700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart3000 : Contour.Forward.part3000.map (adjust convert) = part3000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart3300 : Contour.Forward.part3300.map (adjust convert) = part3300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart3600 : Contour.Forward.part3600.map (adjust convert) = part3600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart3900 : Contour.Forward.part3900.map (adjust convert) = part3900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart4200 : Contour.Forward.part4200.map (adjust convert) = part4200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart4500 : Contour.Forward.part4500.map (adjust convert) = part4500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart4800 : Contour.Forward.part4800.map (adjust convert) = part4800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart5100 : Contour.Forward.part5100.map (adjust convert) = part5100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart5400 : Contour.Forward.part5400.map (adjust convert) = part5400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart5700 : Contour.Forward.part5700.map (adjust convert) = part5700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart6000 : Contour.Forward.part6000.map (adjust convert) = part6000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart6300 : Contour.Forward.part6300.map (adjust convert) = part6300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart6600 : Contour.Forward.part6600.map (adjust convert) = part6600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart6900 : Contour.Forward.part6900.map (adjust convert) = part6900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart7200 : Contour.Forward.part7200.map (adjust convert) = part7200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart7500 : Contour.Forward.part7500.map (adjust convert) = part7500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart7800 : Contour.Forward.part7800.map (adjust convert) = part7800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart8100 : Contour.Forward.part8100.map (adjust convert) = part8100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart8400 : Contour.Forward.part8400.map (adjust convert) = part8400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart8700 : Contour.Forward.part8700.map (adjust convert) = part8700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart9000 : Contour.Forward.part9000.map (adjust convert) = part9000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart9300 : Contour.Forward.part9300.map (adjust convert) = part9300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart9600 : Contour.Forward.part9600.map (adjust convert) = part9600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart9900 : Contour.Forward.part9900.map (adjust convert) = part9900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart10200 : Contour.Forward.part10200.map (adjust convert) = part10200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart10500 : Contour.Forward.part10500.map (adjust convert) = part10500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart10800 : Contour.Forward.part10800.map (adjust convert) = part10800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart11100 : Contour.Forward.part11100.map (adjust convert) = part11100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart11400 : Contour.Forward.part11400.map (adjust convert) = part11400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart11700 : Contour.Forward.part11700.map (adjust convert) = part11700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart12000 : Contour.Forward.part12000.map (adjust convert) = part12000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart12300 : Contour.Forward.part12300.map (adjust convert) = part12300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart12600 : Contour.Forward.part12600.map (adjust convert) = part12600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart12900 : Contour.Forward.part12900.map (adjust convert) = part12900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart13200 : Contour.Forward.part13200.map (adjust convert) = part13200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart13500 : Contour.Forward.part13500.map (adjust convert) = part13500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart13800 : Contour.Forward.part13800.map (adjust convert) = part13800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart14100 : Contour.Forward.part14100.map (adjust convert) = part14100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart14400 : Contour.Forward.part14400.map (adjust convert) = part14400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart14700 : Contour.Forward.part14700.map (adjust convert) = part14700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart15000 : Contour.Forward.part15000.map (adjust convert) = part15000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart15300 : Contour.Forward.part15300.map (adjust convert) = part15300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart15600 : Contour.Forward.part15600.map (adjust convert) = part15600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart15900 : Contour.Forward.part15900.map (adjust convert) = part15900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart16200 : Contour.Forward.part16200.map (adjust convert) = part16200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart16500 : Contour.Forward.part16500.map (adjust convert) = part16500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart16800 : Contour.Forward.part16800.map (adjust convert) = part16800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart17100 : Contour.Forward.part17100.map (adjust convert) = part17100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart17400 : Contour.Forward.part17400.map (adjust convert) = part17400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart17700 : Contour.Forward.part17700.map (adjust convert) = part17700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart18000 : Contour.Forward.part18000.map (adjust convert) = part18000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart18300 : Contour.Forward.part18300.map (adjust convert) = part18300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart18600 : Contour.Forward.part18600.map (adjust convert) = part18600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart18900 : Contour.Forward.part18900.map (adjust convert) = part18900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart19200 : Contour.Forward.part19200.map (adjust convert) = part19200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart19500 : Contour.Forward.part19500.map (adjust convert) = part19500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart19800 : Contour.Forward.part19800.map (adjust convert) = part19800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart20100 : Contour.Forward.part20100.map (adjust convert) = part20100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart20400 : Contour.Forward.part20400.map (adjust convert) = part20400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart20700 : Contour.Forward.part20700.map (adjust convert) = part20700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart21000 : Contour.Forward.part21000.map (adjust convert) = part21000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart21300 : Contour.Forward.part21300.map (adjust convert) = part21300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart21600 : Contour.Forward.part21600.map (adjust convert) = part21600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart21900 : Contour.Forward.part21900.map (adjust convert) = part21900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart22200 : Contour.Forward.part22200.map (adjust convert) = part22200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart22500 : Contour.Forward.part22500.map (adjust convert) = part22500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart22800 : Contour.Forward.part22800.map (adjust convert) = part22800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart23100 : Contour.Forward.part23100.map (adjust convert) = part23100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart23400 : Contour.Forward.part23400.map (adjust convert) = part23400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart23700 : Contour.Forward.part23700.map (adjust convert) = part23700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart24000 : Contour.Forward.part24000.map (adjust convert) = part24000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart24300 : Contour.Forward.part24300.map (adjust convert) = part24300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart24600 : Contour.Forward.part24600.map (adjust convert) = part24600 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart24900 : Contour.Forward.part24900.map (adjust convert) = part24900 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart25200 : Contour.Forward.part25200.map (adjust convert) = part25200 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart25500 : Contour.Forward.part25500.map (adjust convert) = part25500 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart25800 : Contour.Forward.part25800.map (adjust convert) = part25800 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart26100 : Contour.Forward.part26100.map (adjust convert) = part26100 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart26400 : Contour.Forward.part26400.map (adjust convert) = part26400 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart26700 : Contour.Forward.part26700.map (adjust convert) = part26700 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart27000 : Contour.Forward.part27000.map (adjust convert) = part27000 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem rowPart27300 : Contour.Forward.part27300.map (adjust convert) = part27300 :=
  (eqRows_iff ..).mp (by decide +kernel)

theorem before : eqRows (Contour.Forward.rows.map (adjust convert)) rows = true :=
  (eqRows_iff ..).mpr
    (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput (chainInput rowPart0 rowPart300) rowPart600) rowPart900) rowPart1200) rowPart1500) rowPart1800) rowPart2100) rowPart2400) rowPart2700) rowPart3000) rowPart3300) rowPart3600) rowPart3900) rowPart4200) rowPart4500) rowPart4800) rowPart5100) rowPart5400) rowPart5700) rowPart6000) rowPart6300) rowPart6600) rowPart6900) rowPart7200) rowPart7500) rowPart7800) rowPart8100) rowPart8400) rowPart8700) rowPart9000) rowPart9300) rowPart9600) rowPart9900) rowPart10200) rowPart10500) rowPart10800) rowPart11100) rowPart11400) rowPart11700) rowPart12000) rowPart12300) rowPart12600) rowPart12900) rowPart13200) rowPart13500) rowPart13800) rowPart14100) rowPart14400) rowPart14700) rowPart15000) rowPart15300) rowPart15600) rowPart15900) rowPart16200) rowPart16500) rowPart16800) rowPart17100) rowPart17400) rowPart17700) rowPart18000) rowPart18300) rowPart18600) rowPart18900) rowPart19200) rowPart19500) rowPart19800) rowPart20100) rowPart20400) rowPart20700) rowPart21000) rowPart21300) rowPart21600) rowPart21900) rowPart22200) rowPart22500) rowPart22800) rowPart23100) rowPart23400) rowPart23700) rowPart24000) rowPart24300) rowPart24600) rowPart24900) rowPart25200) rowPart25500) rowPart25800) rowPart26100) rowPart26400) rowPart26700) rowPart27000) rowPart27300)

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
