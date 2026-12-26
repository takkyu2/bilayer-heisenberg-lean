module

public import Bilayer.Seventh.Preserve.Hop
public import Bilayer.Seventh.Preserve.Extend
public import Bilayer.Seventh.Preserve.Vote

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

variable {F G : ℕ → Rows} {Z' : Plan}

theorem agree_response (hm : j ≤ m) (hn : j ≤ n) (h : ∀ k ≤ j, F k = G k)
    (ha : Agree j A B) (hc : Agree j C D) (hz : Agree j Z Z') :
    Agree j (responsePlan m F A C Z) (responsePlan n G B D Z') := by
  have hh : Agree j (partialTrace m F (rawLoss A C Z)) (partialTrace n G (rawLoss B D Z')) :=
    (early_agree hm hn h).split.append (later_agree hm hn _ _)
  have hs := self j [seedItem]
  have hk := hz.map (f:=cutOne) (fun _ => le_rfl)
  have e := (((hs.flip.append ha.turn.flip).append hc.turn.flip).append hz.turn).append (ha.act hc)
  have g := (((e.append ha.hop).append hc.hop).append (hs.mul hk).flip).append hh.flip
  exact g.append ((ha.cost hc hz).mul hh).flip

theorem select_src (L : Records) (k : ℕ) :
    select k (raw L) = layerRows k (takePlan Record.src L) := by
  simp only [select,raw,layerRows,takePlan,List.flatMap_map,item,Record.raw]
  rfl

open Slices.Wide7

theorem same_kernel : Agree 5 (kernelPlan 7 stock) (kernelPlan 6 Wide6.stock) :=
  (common_sides Record.x).loss (common_sides Record.y) (common_sides Record.w)

theorem same_response : Agree 5 whole Wide6.whole :=
  agree_response (by decide : 5 ≤ 6) le_rfl prefix_data
    (common_sides Record.x) (common_sides Record.y) (common_sides Record.w)

theorem same_panels (h : Agree 5 result Wide6.result) (k : ℕ) (hk : k ≤ 5) :
    (panels stock result k).flatten = (panels Wide6.stock Wide6.result k).flatten := by
  have hs := (extension.low Record.src).rows (k:=k+1) (by omega)
  simp only [panels_eq sampleRate,Compact.low,select_src,select_realize,hs,h.rows hk]

end Bilayer.Triplet.Cluster.Diagram.Preserve
