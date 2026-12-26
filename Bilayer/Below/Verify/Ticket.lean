module

public import Bilayer.Below.Contact.Large
public import Bilayer.Below.Verify.Rule
public import Bilayer.Below.Column.Init
public import Bilayer.Seventh.Points
public import Bilayer.Stamp.Finish

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation Spin Corner Paths Slices.Wide7
namespace Below

set_option maxHeartbeats 72000000 in
theorem covers_all (t : ℝ) (ht : t ∈ Set.Icc 0 measure.limit) :
    Contact.Funding measure coupon tailCap Contact.Large.cap z₀ t (rate nearPairs t) p a b R gain := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := Point.coordinates ht
      (show measure.limit < 1/239 + 1/10^16 by norm_num [measure,Weighted.Units.limit])
    simp only [val,Q,nearPairs,Slices.Wide6.nearPairs,Weighted.Wide5.nearPairs,measure,Weighted.Units.limit,
      coupon,cash,unit,rate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  intro d hd
  have ht' : (∃ x : ℝ, 0 ≤ x ∧ t = (8501/2390000)*x/(1+x)) ∨
      (∃ x : ℝ, 0 ≤ x ∧ t = 85/23900 + (1501/2390000)*x/(1+x)) := by
    rcases le_total t (85/23900) with h|h
    · exact .inl (Point.coordinates (Set.mem_Icc.mpr ⟨ht.1,h⟩) (by norm_num))
    have hh : t-85/23900 ∈ Set.Icc 0 (15/23900) := by
      refine ⟨sub_nonneg.mpr h,?_⟩
      have hu := ht.2
      norm_num [measure,Weighted.Units.limit] at hu
      linarith
    obtain ⟨x,hx,he⟩ := Point.coordinates hh (show (15:ℝ)/23900 < 1501/2390000 by norm_num)
    exact .inr ⟨x,hx,by linarith⟩
  rcases ht' with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> interval_cases d
  all_goals
    simp only [Contact.Large.cap,standard,tariff,dropPair,Adjacent.freeGain,Adjacent.saving,singleMax,room,
      Spin.factor,stake,busyCount,val,Q,p,a,b,R,gain,nearPairs,Slices.Wide6.nearPairs,Weighted.Wide5.nearPairs,
      measure,Weighted.Units.limit,coupon,tailCap,cash,unit,rate,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end Below

end Bilayer.Triplet.Cluster.Stamp
