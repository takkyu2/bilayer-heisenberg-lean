module

public import Bilayer.Corner.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin


/-! # Rational bounds for the fourth and fifth degree corrections -/

namespace Small5Bend

def U : ℝ := 1995663/10000000
def R : ℝ := 390000/10000000
def V : ℝ := 44550/10000
def K : ℝ := 939/200
def Q : ℝ := 76/300
def a : ℝ := 636126/10000000
def b : ℝ := 53323/10000000
def L : ℝ := 8000/1000000
def M : ℝ := 3

def major (u w : ℝ) (d : ℕ) :=
  debit Q u a b d + 4*debit Q u (a+(1/2)*(R-w)) (b+(1/2)*w) d +
    debit Q u (a+(R-w)) (b+w) d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R)) ∧ debit Q u (a+(R-w)) (b+w) d ≤ K

set_option maxHeartbeats 16000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 1995664/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 390001/10000000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,debit,Spin.debit,cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,L,M,U,traceBound,V,Q,R,K,a,b]
    push_cast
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

theorem tested : Sloped z₀ U a b R V K L M := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : z₀^2 ≤ 1/2 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q
    linarith
  refine ⟨hl,hz,by rw [val]; norm_num [Q],?_⟩
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := tight_le pos hu.1 ha hb hd
  have hh := tight_le pos hu.1 (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := tight_le pos hu.1 (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hw hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  unfold mixed
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

end Small5Bend

end Bilayer.Triplet.Cluster.Corner
