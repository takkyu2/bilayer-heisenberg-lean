module

public import Bilayer.Below.Contact.Folded
public import Bilayer.Below.Four.Rule
public import Bilayer.Below.Four.Unit
public import Bilayer.Stamp.Finish

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Translation Spin Corner Paths Slices.Small6
namespace InnerFour

set_option maxHeartbeats 156000000 in
theorem covers_all (t : ℝ) (ht : t ∈ Set.Icc 0 measure.limit) :
    Contact.Funding measure coupon tailCap Contact.Folded.cap z₀ t (rate nearPairs t) p a b R gain := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := Point.coordinates ht
      (show measure.limit < 1/239 + 1/10^16 by norm_num [measure,Weighted.Units.limit])
    simp only [val,Q,nearPairs,Weighted.Small5.nearPairs,measure,Weighted.Units.limit,
      coupon,cash,unit,rate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  intro d hd
  have ht' : (∃ x : ℝ, 0 ≤ x ∧ t = (5001/2390000)*x/(1+x)) ∨
      (∃ x : ℝ, 0 ≤ x ∧ t = 50/23900 + (3001/2390000)*x/(1+x)) ∨
      (∃ x : ℝ, 0 ≤ x ∧ t = 80/23900 + (1001/2390000)*x/(1+x)) ∨
      (∃ x : ℝ, 0 ≤ x ∧ t = 90/23900 + (1001/2390000)*x/(1+x)) := by
    rcases le_total t (50/23900) with h|h
    · exact .inl (Point.coordinates (Set.mem_Icc.mpr ⟨ht.1,h⟩) (by norm_num))
    right
    rcases le_total t (80/23900) with hi|hi
    · have hc : t-50/23900 ∈ Set.Icc 0 (30/23900) :=
        ⟨sub_nonneg.mpr h,by linarith⟩
      obtain ⟨x,hx,he⟩ := Point.coordinates hc (show (30:ℝ)/23900 < 3001/2390000 by norm_num)
      exact .inl ⟨x,hx,by linarith⟩
    right
    rcases le_total t (90/23900) with hi'|hi'
    · have hc : t-80/23900 ∈ Set.Icc 0 (10/23900) :=
        ⟨sub_nonneg.mpr hi,by linarith⟩
      obtain ⟨x,hx,he⟩ := Point.coordinates hc (show (10:ℝ)/23900 < 1001/2390000 by norm_num)
      exact .inl ⟨x,hx,by linarith⟩
    have hh : t-90/23900 ∈ Set.Icc 0 (10/23900) := by
      refine ⟨sub_nonneg.mpr hi',?_⟩
      have hu := ht.2
      norm_num [measure,Weighted.Units.limit] at hu
      linarith
    obtain ⟨x,hx,he⟩ := Point.coordinates hh (show (10:ℝ)/23900 < 1001/2390000 by norm_num)
    exact .inr ⟨x,hx,by linarith⟩
  rcases ht' with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> interval_cases d
  all_goals
    simp only [Contact.Folded.cap,standard,tariff,dropPair,Adjacent.freeGain,Adjacent.saving,singleMax,room,
      Spin.factor,stake,busyCount,val,Q,p,a,b,R,gain,nearPairs,Weighted.Small5.nearPairs,
      measure,Weighted.Units.limit,coupon,tailCap,cash,unit,rate,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end InnerFour

end Bilayer.Triplet.Cluster.Stamp
