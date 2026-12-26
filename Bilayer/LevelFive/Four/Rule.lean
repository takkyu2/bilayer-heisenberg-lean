module

public import Bilayer.Stamp.Debit
public import Bilayer.Interior.Side.Stable

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


/-! # An averaged first-exit estimate on the radial path -/

namespace Pocket
open Interior

def U : ℝ := 2250000/10000000
def R : ℝ := 540000/10000000
def V : ℝ := 44620/10000
def K : ℝ := 939/200
def G : ℝ := 5
def Q : ℝ := 70/300
def a : ℝ := 73991130/1000000000
def b : ℝ := 4639460/1000000000
def L : ℝ := 29830/1000000
def M : ℝ := 3

def p : ℝ := 1152*(1/240)^2

def gain : ℕ → ℝ
  | 0 => 6350/100000
  | 1 => 5960/100000
  | 2 => 5830/100000
  | 3 => 5580/100000
  | _ => 0

def z₀ := Real.sqrt (Q * Real.sqrt 3)

theorem zpos : 0 < z₀ := by unfold z₀ Q; positivity

theorem val : q z₀ = Q := by
  unfold q z₀ Q
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def major (u w : ℝ) (d : ℕ) := Side.budget z₀ u p a b R w gain d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R)) ∧
    Side.debit z₀ u p a b R R w gain d ≤ Counted.charge G K 3 d

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 12000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2250001/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 540001/10000000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [Counted.charge,K,G,major,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
      Side.cutMove,Marker.Exchange.reward,Marker.Exchange.excess,Marker.Exchange.reduction,
      Marker.Exchange.shift,Marker.Exchange.value,Marker.Exchange.ratio,Adjacent.freeGain,Adjacent.saving,
      singleMax,stake,room,val,max_def,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,
      Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      L,M,U,traceBound,V,Q,R,a,b,p]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

set_option maxHeartbeats 6000000 in
theorem projected_small (u : ℝ) (hu : u ∈ Set.Icc 0 U) (w : ℝ) (hw : w ∈ Set.Icc 0 R)
    (d : ℕ) (hd : d ≤ 1) : smallPrice z₀ u (a+(R-w)) (b+w) d ≤ K + 4*credit u := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2250001/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 540001/10000000 by norm_num [R])
  interval_cases d
  all_goals
    simp only [smallPrice,freePrice,free,singleMax,fullMax,balanceMax,pairRate,dropPair,
      loadPair,mixCost,room,stake,val,Q,K,a,b,R,credit]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

theorem tested : Side.Adequate G z₀ U p a b R V K L M gain := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : 2*z₀^2+b+R ≤ 1 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q b R
    linarith
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨?_,by norm_num [K,G],by norm_num [R,a],projected_small,fun u hu w hw d hd => (checked hu hw hd).2⟩
  refine ⟨hl,hz,by rw [val]; norm_num [Q],hp,by norm_num [p],?_,?_,?_⟩
  · rw [stake,val]; norm_num [Q,p,a]
  · intro u hu
    unfold singleMax stake
    rw [val]
    have h := hu.2
    norm_num [a,Q,U,R] at *
    linarith
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  refine (Side.average_le gain zpos hu.1 hp ha hb hw.1 hw.2 hd).trans ?_
  have h := (checked hu hw hd).1
  unfold major at h
  linarith only [h]

end Pocket

end Bilayer.Triplet.Cluster.Stamp
