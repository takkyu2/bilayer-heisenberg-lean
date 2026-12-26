module

public import Bilayer.Stamp.Debit
public import Bilayer.Seventh.Verify.Mean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


/-! # An averaged first-exit estimate on the radial path -/

namespace Paired

def U : ℝ := 2214736/10000000
def R : ℝ := 570000/10000000
def V : ℝ := 46000/10000
def G : ℝ := 241/48
def Q : ℝ := 68/300
def a : ℝ := 75995607/1000000000
def b : ℝ := 4456643/1000000000
def L : ℝ := 36300/1000000
def M : ℝ := 3

def p : ℝ := 1152*(1/241)^2

def gain : ℕ → ℝ
  | 0 => 5576/100000
  | 1 => 4888/100000
  | 2 => 4441/100000
  | 3 => 3992/100000
  | _ => 0

def major (u w : ℝ) (d : ℕ) :=
  Marker.debit Q u p a b gain d + 4*Marker.debit Q u p (a+(1/2)*(R-w)) (b+(1/2)*w) gain d +
    Marker.debit Q u p (a+(R-w)) (b+w) gain d

def feasible (u w : ℝ) (d : ℕ) : Prop :=
  major u w d ≤ 6*(V+M*(U-u)+L*(d-4*w/R))

set_option maxHeartbeats 40000000 in
theorem checked {u w : ℝ} (hu : u ∈ Set.Icc 0 U) (hw : w ∈ Set.Icc 0 R)
    {d : ℕ} (hd : d ≤ 4) : feasible u w d := by
  obtain ⟨x,hx,rfl⟩ := Point.coordinates hu (show U < 2214737/10000000 by norm_num [U])
  obtain ⟨y,hy,rfl⟩ := Point.coordinates hw (show R < 570001/10000000 by norm_num [R])
  interval_cases d
  all_goals
    simp only [feasible,major,Marker.debit,gain,Adjacent.debit,Adjacent.lower,Paths.debit,Corner.debit,
      Spin.debit,cut2,Corner.cut,loadPair,credit,rootTerm,penalty,lambda,Spin.bound,limit,Spin.factor,
      L,M,U,traceBound,V,Q,R,a,b,p]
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

theorem tested : Marker.Averaged z₀ U p a b R V L M gain := by
  have hl : U ≤ 1/4 := by norm_num [U]
  have hz : 2*z₀^2+b+R ≤ 1 := by
    rw [z₀,Real.sq_sqrt (by unfold Q; positivity)]
    have ht : Real.sqrt 3 ≤ 7/4 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    unfold Q b R
    linarith
  have hp : 0 ≤ p := by norm_num [p]
  refine ⟨hl,hz,by rw [val]; norm_num [Q],hp,by norm_num [p],?_,?_⟩
  · rw [stake,val]; norm_num [Q,p,a]
  intro u hu w hw d hd
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr hw.2
  have hc := Marker.tight_le gain zpos hu.1 hp ha hb hd
  have hh := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw.1)) hd
  have hf := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha h) (add_nonneg hb hw.1) hd
  rw [val] at hc hh hf
  have h₁ := checked hu hw hd
  unfold Marker.average
  unfold feasible major at h₁
  linarith only [h₁,hc,hh,hf]

end Paired

end Bilayer.Triplet.Cluster.Stamp
