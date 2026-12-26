module

public import Bilayer.Stamp.Debit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


/-! # Rational bounds by support size after projection -/

namespace ShortBox

def U : ℝ := 2228950/10000000
def R : ℝ := 560000/10000000
def V : ℝ := 45040/10000
def G : ℝ := 242/48
def K : ℝ := 939/200
def Q : ℝ := 70/300
def a : ℝ := 735062/10000000
def b : ℝ := 50620/10000000
def L : ℝ := 36000/1000000
def M : ℝ := 3

def p : ℝ := 1152*(1/242)^2

def gain : ℕ → ℝ
  | 0 => 646/10000
  | 1 => 609/10000
  | 2 => 601/10000
  | 3 => 580/10000
  | _ => 0

def major (u w : ℝ) (d : ℕ) :=
  Marker.debit Q u p a b gain d + 4*Marker.debit Q u p (a+(1/2)*(R-w)) (b+(1/2)*w) gain d +
    Marker.debit Q u p (a+(R-w)) (b+w) gain d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R)) ∧ Marker.debit Q u p (a+(R-w)) (b+w) gain d ≤ Counted.charge G K 3 d

set_option maxHeartbeats 16000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2228951/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 560001/10000000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,L,M,U,traceBound,V,Q,R,K,a,b,p,Counted.charge,G,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

def z₀ := Real.sqrt (Q * Real.sqrt 3)

theorem zpos : 0 < z₀ := by unfold z₀ Q; positivity

theorem val : q z₀ = Q := by
  unfold q z₀ Q
  rw [Real.sq_sqrt (by positivity)]
  field_simp

set_option maxHeartbeats 6000000 in
theorem projected_small (u : ℝ) (hu : u ∈ Set.Icc 0 U) (w : ℝ) (hw : w ∈ Set.Icc 0 R)
    (d : ℕ) (hd : d ≤ 1) : smallPrice z₀ u (a+(R-w)) (b+w) d ≤ K + 4*credit u := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2228951/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 560001/10000000 by norm_num [R])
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

theorem tested : Marker.Adequate G z₀ U p a b R V K L M gain := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : 2*z₀^2+b+R ≤ 1 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q b R
    linarith
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨by norm_num [K,G],hl,hz,by rw [val]; norm_num [Q],hp,by norm_num [p],?_,?_,?_⟩
  · rw [stake,val]; norm_num [Q,p,a]
  · exact projected_small
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := Marker.tight_le gain zpos hu.1 hp ha hb hd
  have hh := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hw hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  unfold Marker.average
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

end ShortBox

end Bilayer.Triplet.Cluster.Stamp
