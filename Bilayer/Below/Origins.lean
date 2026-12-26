module

public import Bilayer.Below.Tables.Later9Layout

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted Later9

namespace Origins
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def lx := bands 7 (xs Wide7.stock)
def ly := bands 7 (ys Wide7.stock)
def lz := bands 7 (ws Wide7.stock)
def initialRows := separate (early 6 Wide7.localData)
def diagonal (x _y : Item) := along x
def slot (x : Plan) (i : ℕ) := x[i]?.getD seedItem
def line (a : Item) := Compact.scale 24 a.rows


def explicit8 : List Rows := [[],
  line (scatter (slot lx 0) (slot ly 10)),
  line (scatter (slot lx 1) (slot ly 8)),
  line (scatter (slot lx 2) (slot ly 6)),
  line (scatter (slot lx 4) (slot ly 4)),
  line (scatter (slot lx 6) (slot ly 2)),
  line (scatter (slot lx 8) (slot ly 1)),
  line (scatter (slot lx 10) (slot ly 0)),
  line (around (slot lx 0) (slot lx 10)),
  line (around (slot lx 1) (slot lx 8)),
  line (around (slot lx 2) (slot lx 6)),
  line (diagonal (slot lx 4) (slot lx 4)),
  line (around (slot ly 0) (slot ly 10)),
  line (around (slot ly 1) (slot ly 8)),
  line (around (slot ly 2) (slot ly 6)),
  line (diagonal (slot ly 4) (slot ly 4)),
  line (negate (erase (slot lx 0) (slot ly 10))),
  line (negate (erase (slot lx 1) (slot ly 8))),
  line (negate (erase (slot lx 2) (slot ly 6))),
  line (negate (erase (slot lx 4) (slot ly 4))),
  line (negate (erase (slot lx 6) (slot ly 2))),
  line (negate (erase (slot lx 8) (slot ly 1))),
  line (negate (erase (slot lx 10) (slot ly 0))),
  line (negate (timesItem (negate (slot lx 0)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot lx 0)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 0) (slot ly 8)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 1) (slot ly 6)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 2) (slot ly 4)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 4) (slot ly 2)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 6) (slot ly 1)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 8) (slot ly 0)))),
  line (negate (timesItem (negate (slot lx 1)) (slot initialRows 7))),
  line (negate (timesItem (negate (slot lx 2)) (slot initialRows 5))),
  line (negate (timesItem (negate (slot lx 4)) (slot initialRows 3))),
  line (negate (timesItem (negate (slot lx 6)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot lx 8)) (slot initialRows 1))),
  line (negate (timesItem (negate (slot lx 10)) (slot initialRows 0))),
  line (negate (timesItem (negate (slot lx 11)) (slot initialRows 0))),
  line (negate (timesItem (negate (slot ly 0)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot ly 0)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 0) (slot ly 8)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 1) (slot ly 6)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 2) (slot ly 4)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 4) (slot ly 2)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 6) (slot ly 1)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 8) (slot ly 0)))),
  line (negate (timesItem (negate (slot ly 1)) (slot initialRows 7))),
  line (negate (timesItem (negate (slot ly 2)) (slot initialRows 5))),
  line (negate (timesItem (negate (slot ly 4)) (slot initialRows 3))),
  line (negate (timesItem (negate (slot ly 6)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot ly 8)) (slot initialRows 1))),
  line (negate (timesItem (negate (slot ly 10)) (slot initialRows 0))),
  line (negate (timesItem (negate (slot ly 11)) (slot initialRows 0))),
  line (negate (timesItem (negate (slot lz 0)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot lz 0)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 0) (slot ly 8)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 1) (slot ly 6)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 2) (slot ly 4)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 4) (slot ly 2)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 6) (slot ly 1)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 8) (slot ly 0)))),
  line (negate (timesItem (negate (slot lz 1)) (slot initialRows 7))),
  line (negate (timesItem (negate (slot lz 4)) (slot initialRows 3))),
  line (negate (timesItem (negate (slot lz 6)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot lz 8)) (slot initialRows 1))),
  line (negate (timesItem (negate (slot lz 10)) (slot initialRows 0))),
  line (negate (timesItem (negate (slot lz 11)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 0) (slot ly 8)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 1) (slot ly 6)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 2) (slot ly 4)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 4) (slot ly 2)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 6) (slot ly 1)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 8) (slot ly 0)) (slot initialRows 0)))]

theorem paths8 : seg8 = explicit8 := by rfl

def explicit9 : List Rows := [[],
  line (scatter (slot lx 1) (slot ly 10)),
  line (scatter (slot lx 2) (slot ly 8)),
  line (scatter (slot lx 4) (slot ly 6)),
  line (scatter (slot lx 6) (slot ly 4)),
  line (scatter (slot lx 8) (slot ly 2)),
  line (scatter (slot lx 10) (slot ly 1)),
  line (around (slot lx 1) (slot lx 10)),
  line (around (slot lx 2) (slot lx 8)),
  line (around (slot lx 4) (slot lx 6)),
  line (around (slot ly 1) (slot ly 10)),
  line (around (slot ly 2) (slot ly 8)),
  line (around (slot ly 4) (slot ly 6)),
  line (negate (erase (slot lx 1) (slot ly 10))),
  line (negate (erase (slot lx 2) (slot ly 8))),
  line (negate (erase (slot lx 4) (slot ly 6))),
  line (negate (erase (slot lx 6) (slot ly 4))),
  line (negate (erase (slot lx 8) (slot ly 2))),
  line (negate (erase (slot lx 10) (slot ly 1))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 0) (slot ly 10)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 1) (slot ly 8)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 8) (slot ly 1)))),
  line (negate (timesItem (negate (slot lx 0)) (erase (slot lx 10) (slot ly 0)))),
  line (negate (timesItem (negate (slot lx 1)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot lx 1)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot lx 1)) (erase (slot lx 8) (slot ly 0)))),
  line (negate (timesItem (negate (slot lx 8)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot lx 10)) (slot initialRows 1))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 0) (slot ly 10)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 1) (slot ly 8)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 8) (slot ly 1)))),
  line (negate (timesItem (negate (slot ly 0)) (erase (slot lx 10) (slot ly 0)))),
  line (negate (timesItem (negate (slot ly 1)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot ly 1)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot ly 1)) (erase (slot lx 0) (slot ly 8)))),
  line (negate (timesItem (negate (slot ly 8)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot ly 10)) (slot initialRows 1))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 0) (slot ly 10)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 1) (slot ly 8)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 8) (slot ly 1)))),
  line (negate (timesItem (negate (slot lz 0)) (erase (slot lx 10) (slot ly 0)))),
  line (negate (timesItem (negate (slot lz 1)) (cutOne (slot lz 10)))),
  line (negate (timesItem (negate (slot lz 1)) (cutOne (slot lz 11)))),
  line (negate (timesItem (negate (slot lz 1)) (erase (slot lx 0) (slot ly 8)))),
  line (negate (timesItem (negate (slot lz 1)) (erase (slot lx 8) (slot ly 0)))),
  line (negate (timesItem (negate (slot lz 6)) (slot initialRows 3))),
  line (negate (timesItem (negate (slot lz 8)) (slot initialRows 2))),
  line (negate (timesItem (negate (slot lz 10)) (slot initialRows 1))),
  line (negate (timesItem (timesItem (slot lx 0) (slot ly 0)) (cutOne (slot lz 10)))),
  line (negate (timesItem (timesItem (slot lx 0) (slot ly 10)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 1) (slot ly 8)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 2) (slot ly 6)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 4) (slot ly 4)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 6) (slot ly 2)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 8) (slot ly 1)) (slot initialRows 0))),
  line (negate (timesItem (timesItem (slot lx 10) (slot ly 0)) (slot initialRows 0)))]

theorem paths9 : seg9 = explicit9 := by rfl

theorem seg31 :
    seg8ABABB = [line (negate (timesItem (negate (slot lx 1)) (slot initialRows 7)))] := by
  rfl


end Origins

end Bilayer.Triplet.Cluster.Diagram.Slices
