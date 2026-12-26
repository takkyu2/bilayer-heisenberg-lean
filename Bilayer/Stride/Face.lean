module

public import Bilayer.Stride.Prices

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Below
open Interior


set_option linter.unusedSimpArgs false

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 12000 in
theorem check_face {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : face u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2235362/10000000 by norm_num [U])
  by_cases hd' : d = 1
  · subst d
    rcases le_total w (R/4) with he|he
    · obtain ⟨y,hy,rfl⟩ := Point.coordinates (show w ∈ Set.Icc 0 (R/4) from ⟨hw.1,he⟩)
        (by norm_num [R] : R/4 < 146751/10000000)
      simp only [face,Stride.rebateOne,major,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
        Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
        Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
        singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,
        Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
        ticket,M,U,traceBound,regularV,Q,R,a,b,p]
      norm_num
      rw [← sub_nonneg]
      ring_nf
      field_simp
      ring_nf
      positivity
    · obtain ⟨y,hy,he'⟩ := Point.coordinates
        (show w-R/4 ∈ Set.Icc 0 (R-R/4) from ⟨sub_nonneg.mpr he,sub_le_sub_right hw.2 _⟩)
        (by norm_num [R] : R-R/4 < 440251/10000000)
      rw [sub_eq_iff_eq_add.mp he']
      simp only [face,Stride.rebateOne,major,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
        Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
        Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
        singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,
        Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
        ticket,M,U,traceBound,regularV,Q,R,a,b,p]
      norm_num
      rw [← sub_nonneg]
      ring_nf
      field_simp
      ring_nf
      positivity
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 587001/10000000 by norm_num [R])
  interval_cases d <;> try contradiction
  all_goals
    simp only [face,Stride.rebateOne,major,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
      Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
      Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
      singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,
      Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      ticket,M,U,traceBound,regularV,Q,R,a,b,p]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

theorem at_sphere {u : ℝ} (hu : u ∈ Set.Icc 0 U) (w : ℝ) (hw : w ∈ Set.Icc 0 R)
    (d : ℕ) (hd : d ≤ 4) :
    Stride.full z₀ u p a b R w gain d ≤
      6*(regularV + M*(U-u) + 4*credit (raised u) + ticket w*(d-4*w/R)) := by
  have hc := Stride.mean_le gain zpos hu.1 (by norm_num [p] : 0 ≤ p) (by norm_num [a] : 0 ≤ a)
    (by norm_num [b] : 0 ≤ b) hw.1 hw.2 hd
  have hh := check_face hu hw hd
  unfold face major at hh
  linarith only [hc,hh]

end Below

end Bilayer.Triplet.Cluster.Stamp
