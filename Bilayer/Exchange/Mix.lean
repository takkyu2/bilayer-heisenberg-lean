module

public import Bilayer.Exchange.Norm

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function Diagram

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M : Finset R}
variable {a a' b b' c c' z u : ℝ}

theorem change₂ {f : Poly R → Poly R → Poly R} {k : ℝ} (hk : 0 ≤ k)
    (hx : Change x x' a a') (hy : Change y y' b b')
    (eq : f x' y' - f x y = f (x'-x) y' + f x (y'-y))
    (h₀ : total (f x y) ≤ k * total x * total y)
    (h₁ : total (f (x'-x) y') ≤ k * total (x'-x) * total y')
    (h₂ : total (f x (y'-y)) ≤ k * total x * total (y'-y)) :
    Change (f x y) (f x' y') (k*a*b) (k*a'*b') := by
  refine ⟨h₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.1 hk) hy.1
    (total_nonneg _) (mul_nonneg hk hx.lo)),?_⟩
  rw [eq]
  refine (total_add ..).trans ((add_le_add
    (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hk) hy.finish
      (total_nonneg _) (mul_nonneg hk (sub_nonneg.mpr hx.le))))
    (h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx.1 hk) hy.2
      (total_nonneg _) (mul_nonneg hk hx.lo)))).trans_eq ?_)
  ring

def ratio (z : ℝ) := (817/500)/(6*q z)

theorem cross_change (hz : 0 < z) (h : i ≠ j)
    (hx : Change x x' a a') (hy : Change y y' b b')
    (h₀ : EndPiece i j x) (h₁ : EndPiece i j x')
    (h₂ : EndPiece j i y) (h₃ : EndPiece j i y') (hv : Filled i v) (hv' : Clear j v) :
    Change (sym z i j x v y) (sym z i j x' v y')
      (ratio z * total v * a*b) (ratio z * total v * a'*b') := by
  have hu {X Y : Poly R} (hX : EndPiece i j X) (hY : EndPiece j i Y) :
      total (sym z i j X v Y) ≤ ratio z * total v * total X * total Y := by
    exact (sym_total hz h hX hv hv' hY.2.1 hY.1 (.inr hY.2.2)).trans_eq (by unfold ratio; ring)
  apply change₂ (f:=fun X Y => sym z i j X v Y)
    (by unfold ratio; have := q_pos hz; have := total_nonneg v; positivity) hx hy _
    (hu h₀ h₂) (hu (h₁.sub h₀) h₃) (hu h₀ (h₃.sub h₂))
  simp only [sym,sub_mul,mul_sub,map_sub]
  abel

theorem self_change (hz : 0 < z) (h : i ≠ j)
    (hx : Change x x' a a') (h₀ : EndPiece i j x) (h₁ : EndPiece i j x')
    (hv : Filled j v) (hv' : Clear i v) :
    Change (x * sink z i j (x*v)) (x' * sink z i j (x'*v))
      (ratio z/2 * total v * a*a) (ratio z/2 * total v * a'*a') := by
  let F := fun X Y => (1/2 : ℂ) • sym z i j X Y v
  have hu {X Y : Poly R} (hX : EndPiece i j X) (hY : EndPiece i j Y) :
      total (F X Y) ≤ ratio z/2 * total v * total X * total Y := by
    unfold F
    rw [total_smul,norm_div,norm_one,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (sym_total hz h hX hY.1 hY.2.1 hv' hv
      (.inl hY.2.2)) (by norm_num)).trans_eq ?_
    unfold ratio
    ring
  have eq (u : Poly R) : F u u = u*sink z i j (u*v) := by
    unfold F
    rw [sym,← two_smul ℂ,smul_smul]
    norm_num
  rw [← eq,← eq x']
  apply change₂ (f:=F)
    (by unfold ratio; have := q_pos hz; have := total_nonneg v; positivity) hx hx _
    (hu h₀ h₀) (hu (h₁.sub h₀) h₁) (hu h₀ (h₁.sub h₀))
  simp only [F,sym,sub_mul,mul_sub,map_sub,smul_add,smul_sub]
  abel

end Bilayer.Triplet.Cluster.Marker.Exchange
