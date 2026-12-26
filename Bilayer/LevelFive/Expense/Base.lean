module

public import Bilayer.LevelFive.Expense.Costs

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Diagram.Compact Weighted Gates Overlap
open Wide7 (mask stock localData)

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

def gateUnits : Units := ⟨68,100,1,240⟩

def edgeX := fresh 7 (xs stock)
def edgeY := fresh 7 (ys stock)
def both := fresh 7 (ws stock)
def localPlan := reprice (separate (early 6 localData))
def traces := cutZ both

def subtotalPlan := Gates.Deep.front gateUnits 6 left rightHand leftFee rightFee middleFee charges cuts
def upGrid := Gates.Deep.upper watchPoints left rightHand (left ++ rightHand ++ middle)
def downGrid := Gates.Deep.lower gateUnits watchPoints 6 left rightHand bottom

theorem allowed : Gates.allowed Wide7.chart watchPoints := by decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
