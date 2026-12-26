module

public import Bilayer.Cluster.Charge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}


namespace Point

def U : ℝ := 1761/10000
def R : ℝ := 2148/10000
def V : ℝ := 4622/1000
def L : ℝ := 635/10000
def K : ℝ := 1189/200
def Q : ℝ := 293/1000

def major (u b : ℝ) (d : ℕ) :=
  charge Q u 0 0 d + 4*charge Q u ((1/2)*(R-b)) ((1/2)*b) d +
    charge Q u (R-b) b d

def feasible (u b : ℝ) (d : ℕ) : Prop :=
  major u b d ≤ 6*(V+L*(d-4*b/R)) ∧ charge Q u (R-b) b d ≤ K

theorem coordinates {a b x : ℝ} (h : x ∈ Set.Icc 0 a) (hb : a < b) :
    ∃ y : ℝ, 0 ≤ y ∧ x = b*y/(1+y) := by
  have h₀ := h.1
  have h₁ := sub_pos.mpr (h.2.trans_lt hb)
  refine ⟨x/(b-x),by positivity,?_⟩
  have ht : 0 < 1+x/(b-x) := by positivity
  rw [eq_div_iff ht.ne']
  field_simp
  ring

set_option maxHeartbeats 16000000 in
theorem checked {u b : ℝ} (hu : u ∈ Set.Icc 0 U) (hb : b ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u b d := by
  obtain ⟨x,hx,rfl⟩ := coordinates hu (show U < 17611/100000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := coordinates hb (show R < 21481/100000 by norm_num [R])
  interval_cases d <;> constructor
  all_goals
    simp only [major,charge,loadPair,credit,scatterBound,traceBound,V,L,Q,R,K]
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

theorem tested {z : ℝ} (hz : 0 < z) (hq : q z = Q) : Tests z U R V L K := by
  intro u hu b hb d hd
  have ha := sub_nonneg.mpr hb.2
  have hc := price_le hz hu.1 le_rfl le_rfl hd
  have hh := price_le hz hu.1 (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) ha)
    (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hb.1) hd
  have hf := price_le hz hu.1 ha hb.1 hd
  rw [hq] at hc hh hf
  obtain ⟨h₁,h₂⟩ := checked hu hb hd
  refine ⟨?_,hf.trans (add_le_add h₂ le_rfl)⟩
  simp only [blend,zero_add]
  unfold major at h₁
  linarith only [h₁,hc,hh,hf]

def z₀ := Real.sqrt (Q * Real.sqrt 3)

theorem pos : 0 < z₀ := by unfold z₀ Q; positivity

theorem val : q z₀ = Q := by
  unfold q z₀ Q
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem large {n : ℕ} {g : ℝ} (hn : 0 < n) (hg : 119/20 ≤ g)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-1189/200) := by
  have he : 2*pairError z₀ U ≤ 284/1000 := by
    norm_num [pairError,dropPair,stake,credit,loadPair,val,Q,U]
  refine (tested pos val).gap hn pos (by norm_num [U]) (by norm_num [U])
    (by linarith) (by norm_num [R]) ?_ ?_ hX
  · unfold V R; linarith only [he,hg]
  unfold scale credit U
  linarith only [hg]

end Point

end Bilayer.Triplet.Cluster

namespace Bilayer.Triplet
open Translation

theorem gap_595 {g : ℝ} (hg : 119/20 ≤ g) : UniformGap g (g-1189/200) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact Cluster.Point.large h hg hx

end Bilayer.Triplet
