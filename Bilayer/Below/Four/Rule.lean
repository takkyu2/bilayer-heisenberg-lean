module

public import Bilayer.Stamp.Debit
public import Bilayer.Interior.Side.Simpson

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


/-! # An averaged first-exit estimate on the radial path -/

namespace InnerFour
open Interior

def U : ℝ := 2260676/10000000
def R : ℝ := 680000/10000000
def V : ℝ := 45350/10000
def G : ℝ := 239/48
def Q : ℝ := 70/300
def a : ℝ := 74844860/1000000000
def b : ℝ := 4719430/1000000000
def L : ℝ := 383835/10000000
def M : ℝ := 3

def p : ℝ := 1152*(1/239)^2

def gain : ℕ → ℝ
  | 0 => 6442/100000
  | 1 => 6394/100000
  | 2 => 6261/100000
  | 3 => 6012/100000
  | _ => 0

def z₀ := Real.sqrt (Q * Real.sqrt 3)

theorem zpos : 0 < z₀ := by unfold z₀ Q; positivity

theorem val : q z₀ = Q := by
  unfold q z₀ Q
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def major (u w : ℝ) (d : ℕ) := Side.budget z₀ u p a b R w gain d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R))

set_option maxHeartbeats 125000000 in
set_option maxRecDepth 12000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2260677/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 680001/10000000 by norm_num [R])
  interval_cases d
  all_goals
    simp only [feasible,major,Side.budget,Side.debit,Side.estimate,Side.discount,Side.rootLower,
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

theorem tested : Side.Fenced z₀ U p a b R V L M gain := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : 2*z₀^2+b+R ≤ 1 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q b R
    linarith
  have hp : 0 ≤ p := by norm_num [p]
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
  have h := checked hu hw hd
  unfold feasible major at h
  linarith only [h]

end InnerFour

end Bilayer.Triplet.Cluster.Stamp
