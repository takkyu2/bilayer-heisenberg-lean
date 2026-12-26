module

public import Bilayer.Counted.Slope

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted


/-! # Rational bounds by support size after projection -/

namespace Small6Fine

def U : ℝ := 2143726/10000000
def R : ℝ := 572000/10000000
def V : ℝ := 46692/10000
def G : ℝ := 167/32
def K : ℝ := 939/200
def Q : ℝ := 69/300
def a : ℝ := 657949/10000000
def b : ℝ := 42787/10000000
def L : ℝ := 7500/1000000
def M : ℝ := 3

def p : ℝ := 1152*(2/501)^2

def major (u w : ℝ) (d : ℕ) :=
  debit Q u p a b d + 4*debit Q u p (a+(1/2)*(R-w)) (b+(1/2)*w) d +
    debit Q u p (a+(R-w)) (b+w) d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R)) ∧ debit Q u p (a+(R-w)) (b+w) d ≤ Counted.charge G K 3 d

set_option maxHeartbeats 16000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2143727/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 572001/10000000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,debit,Corner.debit,Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,L,M,U,traceBound,V,Q,R,K,a,b,p,Counted.charge,G,max_def]
    norm_num
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

def z₀ := Real.sqrt (Q * Real.sqrt 3)

theorem pos : 0 < z₀ := by unfold z₀ Q; positivity

theorem val : q z₀ = Q := by
  unfold q z₀ Q
  rw [Real.sq_sqrt (by positivity)]
  field_simp

set_option maxHeartbeats 6000000 in
theorem projected_small (u : ℝ) (hu : u ∈ Set.Icc 0 U) (w : ℝ) (hw : w ∈ Set.Icc 0 R)
    (d : ℕ) (hd : d ≤ 1) : smallPrice z₀ u (a+(R-w)) (b+w) d ≤ K + 4*credit u := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2143727/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 572001/10000000 by norm_num [R])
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

theorem tested : Adequate G z₀ U p a b R V K L M := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : z₀^2 ≤ 1/2 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q
    linarith
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨by norm_num [K,G],hl,hz,by rw [val]; norm_num [Q],hp,by norm_num [p],?_,?_,?_⟩
  · rw [stake,val]; norm_num [Q,p,a]
  · exact projected_small
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := tight_le pos hu.1 hp ha hb hd
  have hh := tight_le pos hu.1 hp (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := tight_le pos hu.1 hp (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hw hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  unfold mixed
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

end Small6Fine

end Bilayer.Triplet.Cluster.Paths
