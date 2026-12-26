module

public import Bilayer.Diagram.Stability
public import Bilayer.Cluster.Numerical

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A rational rectangle for a third-order centre -/

namespace Three

def U : ℝ := 18853/100000
def R : ℝ := 140/1000
def V : ℝ := 4994/1000
def K : ℝ := 584/100
def Q : ℝ := 5/18
def a : ℝ := 5263/100000
def b : ℝ := 26/10000

def major (u w : ℝ) (d : ℕ) :=
  charge Q u a b d + 4*charge Q u (a+(1/2)*(R-w)) (b+(1/2)*w) d +
    charge Q u (a+(R-w)) (b+w) d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*V ∧ charge Q u (a+(R-w)) (b+w) d ≤ K

set_option maxHeartbeats 16000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 18854/100000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 14001/100000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,charge,loadPair,credit,scatterBound,traceBound,V,Q,R,K,a,b]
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

theorem tested : Bounds z₀ U a b R V K := by
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := price_le pos hu.1 ha hb hd
  have hh := price_le pos hu.1 (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := price_le pos hu.1 (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hw hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  unfold blend
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

end Three

end Bilayer.Triplet.Cluster.Diagram
