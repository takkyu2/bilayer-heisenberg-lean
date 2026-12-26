module

public import Bilayer.Cluster.Jet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Exact finite differences of the vacuum column

On each bond the column is a quartic. Its directional derivative is the
conjugated excitation operator on the same direction. The three sample
points give an identity in the nilpotent algebra, with no integration. -/

variable {i j : R} {V : Op R}

def touch (i j : R) (Y : Poly R) := hit i Y + away i (hit j Y)
def twice (i j : R) (Y : Poly R) := hit i Y * away i (hit j Y)

theorem jet_scale (i j : R) (Y : Poly R) (a : ℂ) :
    jet i j (a • Y) = 1 + a • touch i j Y + (a^2) • twice i j Y := by
  rw [jet,map_smul,map_smul,map_smul,touch,twice,add_mul,one_mul,mul_add,mul_one,
    smul_mul_assoc,mul_smul_comm,smul_smul,sq,smul_add]
  abel

theorem jet_touch (i j : R) (Y : Poly R) (a : ℂ) :
    jet i j (a • Y) * touch i j Y = touch i j Y + (2*a) • twice i j Y := by
  let A := hit i Y
  let B := away i (hit j Y)
  have ha : A * A = 0 := hit_annihilate _ _ _
  have hb : B * B = 0 := ((filled_hit j Y).away' i).mul_zero ((filled_hit j Y).away' i)
  have e : touch i j Y * touch i j Y = (2:ℂ) • twice i j Y := by
    change (A+B)*(A+B) = (2:ℂ) • (A*B)
    rw [add_mul,mul_add,mul_add,ha,hb,mul_comm B A,two_smul,zero_add,add_zero]
  have f : twice i j Y * touch i j Y = 0 := by
    change A*B*(A+B) = 0
    linear_combination B * ha + A * hb
  rw [jet_scale,add_mul,add_mul,one_mul,smul_mul_assoc,smul_mul_assoc,e,f,smul_zero,
    add_zero,smul_smul,mul_comm a]

theorem fluctuate_touch (h : OnPair i j V) (X Y : Poly R) :
    fluct V X Y = fluct V X (touch i j Y) := by
  have he : Y = touch i j Y + away i (away j Y) := by
    rw [touch,add_assoc,← map_add,add_comm (hit j Y),split_hit,add_comm,split_hit]
  have h₀ := h.fluct_vanish (hit_away i (away j Y))
    (by rw [hit_away_comm,hit_away,map_zero]) X
  conv_lhs => rw [he,map_add,h₀,add_zero]

theorem dressed_add_jet (V : Op R) (i j : R) (C Y X : Poly R) :
    dressed V (jet i j (C+Y)) X =
      jet i j (-Y) * dressed V (jet i j C) (jet i j Y * X) := by
  rw [dressed_eq,dressed_eq,reciprocal_jet,reciprocal_jet,neg_add,jet_add,jet_add]
  ring_nf

theorem fluct_formula (h : OnPair i j V) (C Y : Poly R) (a : ℂ) :
    let L := dressed V (jet i j C)
    let Z := touch i j Y
    let W := twice i j Y
    fluct V (jet i j (C+a • Y)) Y =
      jet i j ((-a) • Y) * L (Z + (2*a) • W) -
      (Z + (2*(-a)) • W) * L (jet i j (a • Y)) := by
  dsimp only
  rw [fluctuate_touch h,fluct_eq,dressed_add_jet,dressed_add_jet,jet_touch,mul_one,← neg_smul]
  rw [mul_right_comm (jet _ _ _),jet_touch]

set_option maxHeartbeats 800000 in
theorem simpson (h : OnPair i j V) (C Y : Poly R) :
    dressed V (jet i j (C+Y)) 1 - dressed V (jet i j C) 1 =
      (1/6:ℂ) • (fluct V (jet i j C) Y +
        (4:ℂ) • fluct V (jet i j (C+(1/2:ℂ) • Y)) Y + fluct V (jet i j (C+Y)) Y) := by
  have f₀ := fluct_formula h C Y 0
  have f₁ := fluct_formula h C Y 1
  have f₂ := fluct_formula h C Y (1/2)
  dsimp only at f₀ f₁ f₂
  simp only [zero_smul,add_zero] at f₀
  simp only [one_smul] at f₁
  rw [f₀,f₂,f₁,dressed_add_jet,mul_one]
  have he := jet_scale i j Y 1
  have he' := jet_scale i j Y (-1)
  rw [one_smul] at he
  rw [neg_smul,one_smul] at he'
  simp only [he,he',jet_scale,jet_zero,map_add,map_smul,mul_add,add_mul,one_mul,
    smul_mul_assoc,mul_smul_comm]
  module

end Bilayer.Triplet.Cluster
