module

public import Bilayer.LevelFive.Forward.Proofs.Convert
public import Bilayer.LevelFive.Forward.Proofs.AllData
public import Bilayer.Contour.Forward.Proofs.AllData

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem chainOutput {α : Type} {A B C D : List α} {f : α → α}
    (h : A.map f = B) (k : C.map f = D) : (A ++ C).map f = B ++ D := by
  rw [List.map_append,h,k]

theorem match_group00 : Contour.Forward.Proofs.group00.map (List.map (adjust convert)) = group00 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group01 : Contour.Forward.Proofs.group01.map (List.map (adjust convert)) = group01 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group02 : Contour.Forward.Proofs.group02.map (List.map (adjust convert)) = group02 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group03 : Contour.Forward.Proofs.group03.map (List.map (adjust convert)) = group03 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group04 : Contour.Forward.Proofs.group04.map (List.map (adjust convert)) = group04 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group05 : Contour.Forward.Proofs.group05.map (List.map (adjust convert)) = group05 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group06 : Contour.Forward.Proofs.group06.map (List.map (adjust convert)) = group06 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group07 : Contour.Forward.Proofs.group07.map (List.map (adjust convert)) = group07 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group08 : Contour.Forward.Proofs.group08.map (List.map (adjust convert)) = group08 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group09 : Contour.Forward.Proofs.group09.map (List.map (adjust convert)) = group09 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group10 : Contour.Forward.Proofs.group10.map (List.map (adjust convert)) = group10 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group11 : Contour.Forward.Proofs.group11.map (List.map (adjust convert)) = group11 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group12 : Contour.Forward.Proofs.group12.map (List.map (adjust convert)) = group12 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group13 : Contour.Forward.Proofs.group13.map (List.map (adjust convert)) = group13 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group14 : Contour.Forward.Proofs.group14.map (List.map (adjust convert)) = group14 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group15 : Contour.Forward.Proofs.group15.map (List.map (adjust convert)) = group15 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group16 : Contour.Forward.Proofs.group16.map (List.map (adjust convert)) = group16 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group17 : Contour.Forward.Proofs.group17.map (List.map (adjust convert)) = group17 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group18 : Contour.Forward.Proofs.group18.map (List.map (adjust convert)) = group18 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group19 : Contour.Forward.Proofs.group19.map (List.map (adjust convert)) = group19 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group20 : Contour.Forward.Proofs.group20.map (List.map (adjust convert)) = group20 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group21 : Contour.Forward.Proofs.group21.map (List.map (adjust convert)) = group21 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group22 : Contour.Forward.Proofs.group22.map (List.map (adjust convert)) = group22 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group23 : Contour.Forward.Proofs.group23.map (List.map (adjust convert)) = group23 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group24 : Contour.Forward.Proofs.group24.map (List.map (adjust convert)) = group24 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group25 : Contour.Forward.Proofs.group25.map (List.map (adjust convert)) = group25 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group26 : Contour.Forward.Proofs.group26.map (List.map (adjust convert)) = group26 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group27 : Contour.Forward.Proofs.group27.map (List.map (adjust convert)) = group27 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group28 : Contour.Forward.Proofs.group28.map (List.map (adjust convert)) = group28 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group29 : Contour.Forward.Proofs.group29.map (List.map (adjust convert)) = group29 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group30 : Contour.Forward.Proofs.group30.map (List.map (adjust convert)) = group30 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem match_group31 : Contour.Forward.Proofs.group31.map (List.map (adjust convert)) = group31 :=
  (same_iff_eq ..).mp (by decide +kernel)

theorem after : same (Contour.Forward.Proofs.batches.map (List.map (adjust convert))) batches = true :=
  (same_iff_eq ..).mpr
    (chainOutput (chainOutput (chainOutput (chainOutput (chainOutput match_group00 match_group01) (chainOutput match_group02 match_group03)) (chainOutput (chainOutput match_group04 match_group05) (chainOutput match_group06 match_group07))) (chainOutput (chainOutput (chainOutput match_group08 match_group09) (chainOutput match_group10 match_group11)) (chainOutput (chainOutput match_group12 match_group13) (chainOutput match_group14 match_group15)))) (chainOutput (chainOutput (chainOutput (chainOutput match_group16 match_group17) (chainOutput match_group18 match_group19)) (chainOutput (chainOutput match_group20 match_group21) (chainOutput match_group22 match_group23))) (chainOutput (chainOutput (chainOutput match_group24 match_group25) (chainOutput match_group26 match_group27)) (chainOutput (chainOutput match_group28 match_group29) (chainOutput match_group30 match_group31)))))

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
