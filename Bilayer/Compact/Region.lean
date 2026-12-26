module

public import Bilayer.Tight.Stability
public import Bilayer.Compact.Input

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A rational rectangle for a fourth-order centre -/

namespace Four

def U : ℝ := 196281/1000000
def R : ℝ := 114/1000
def V : ℝ := 4896/1000
def K : ℝ := 45/8
def Q : ℝ := 5/18
def a : ℝ := 66677/1000000
def b : ℝ := 4992/1000000
def L : ℝ := 1/25

def major (u w : ℝ) (d : ℕ) :=
  debit Q u a b d + 4*debit Q u (a+(1/2)*(R-w)) (b+(1/2)*w) d +
    debit Q u (a+(R-w)) (b+w) d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+L*(d-4*w/R)) ∧ debit Q u (a+(R-w)) (b+w) d ≤ K

set_option maxHeartbeats 16000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 196282/1000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 11401/100000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,debit,loadPair,credit,portion,L,scatterBound,traceBound,V,Q,R,K,a,b]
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

theorem tested : Test z₀ U a b R V K L := by
  have hl : U ≤ 1 := by norm_num [U]
  refine ⟨hl,?_⟩
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := tight_le pos hu.1 (hu.2.trans hl) ha hb hd
  have hh := tight_le pos hu.1 (hu.2.trans hl) (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := tight_le pos hu.1 (hu.2.trans hl) (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hw hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  unfold mixed
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

end Four

end Bilayer.Triplet.Cluster.Diagram
