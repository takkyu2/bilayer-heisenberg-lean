module

public import Bilayer.Below.Short.Costs

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
open Diagram.Compact Weighted Gates Overlap

set_option maxRecDepth 1200000
set_option maxHeartbeats 0
set_option Elab.async false

def edgeX := fresh 6 (xs stock)
def edgeY := fresh 6 (ys stock)
def both := fresh 6 (ws stock)
def localPlan := reprice (separate (early 5 localData))
def traces := cutZ both

theorem allowed : Gates.allowed chart watchPoints := by decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
