module

public import Bilayer.Stamp.EastRule
public import Bilayer.Stamp.Envelope
public import Bilayer.Stamp.Finish

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation Spin Corner Paths Slices.Wide6
namespace East

set_option maxHeartbeats 32000000 in
theorem covers_all (t : ℝ) (ht : t ∈ Set.Icc 0 (2/494)) :
    Budget Wind.measure Wind.coupon Wind.tailCap z₀ t (rate nearPairs t) p a b R gain := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates ht
    (show (2:ℝ)/494 < 2/494 + 1/10^16 by norm_num)
  constructor
  · simp only [val,Q,nearPairs,Weighted.Wide5.nearPairs,Wind.measure,Weighted.Units.limit,
      Wind.coupon,cash,unit,rate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  intro d hd
  interval_cases d
  all_goals
    simp only [standard,tariff,dropPair,Adjacent.freeGain,Adjacent.saving,singleMax,room,
      Spin.factor,stake,busyCount,val,Q,p,a,b,R,gain,nearPairs,Weighted.Wide5.nearPairs,
      Wind.measure,Weighted.Units.limit,Wind.coupon,Wind.tailCap,cash,unit,rate,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end East

end Bilayer.Triplet.Cluster.Stamp
