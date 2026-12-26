module

public import Bilayer.Triplet.Deviation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Exact change of energy scale

Taking a multiple of the triplet count out of the interaction changes the
inverse coupling and the eigenvalue by the same factor. -/

def corrected (V : Op R) (q : ℝ) : Op R := V - (q:ℂ) • number

theorem corrected_eq (V : Op R) (q : ℝ) (x : Poly R) :
    corrected V q x = V x - (q:ℂ) • number x := rfl

theorem Equation.corrected {V : Op R} {x : Poly R} {t : ℝ} {e : ℂ}
    (h : Equation V t x e) {u q : ℝ} (he : (1-u*q)*t = u) :
    Equation (Triplet.corrected V q) u x (((1-u*q:ℝ):ℂ)*e) := by
  rw [Equation,corrected_eq,mul_smul,← h,smul_add,smul_smul,← Complex.ofReal_mul,he]
  push_cast
  module

theorem dressed_corrected (V : Op R) (q : ℝ) (x : Poly R) :
    dressed (corrected V q) x 1 = dressed V x 1 - (q:ℂ) • weighted x := by
  rw [dressed_one,dressed_one,corrected_eq,mul_sub,mul_smul_comm,weighted,mul_comm (number x)]

theorem fluct_corrected (V : Op R) (q : ℝ) {x : Poly R} (hx : x 0 = 1) (y : Poly R) :
    fluct (corrected V q) x y = fluct V x y - (q:ℂ) • number y := by
  rw [fluct_eq,dressed_corrected,fluct_eq,dressed_eq,dressed_eq V x y,corrected_eq,number_mul,mul_sub,
    mul_smul_comm,mul_add,← mul_assoc,← mul_assoc,reciprocal_mul hx,one_mul,
    mul_comm (reciprocal x) (number x),← weighted,sub_mul,smul_mul_assoc,smul_add]
  abel

open Translation
variable {n : ℕ} {z u t : ℝ}

def reduced (z u : ℝ) (n : ℕ) := corrected (adjusted z (inPlane n)) (4*credit u)

theorem edge_accum (v : Rung n → BellVec n) :
    ∑ i : Rung n, ∑ a : Bool, (v i + v (i+lattice n a)) = (4:ℂ) • (∑ i, v i) := by
  rw [sum_comm]
  have h (a : Bool) : ∑ i, (v i + v (i+lattice n a)) = (∑ i, v i) + ∑ i, v i := by
    rw [sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (lattice n a)) _ _ fun i => rfl
  simp only [h,Fintype.sum_bool]
  module

theorem sum_remainder (hn : 0 < n) (z u : ℝ) (x : BellVec n) :
    dressed (reduced z u n) x 1 =
      (∑ i : Rung n, ∑ a : Bool, remainder z u i (i+lattice n a) x) +
      ∑ i : Rung n, ∑ a : Bool, seed z i (i+lattice n a) := by
  rw [reduced, dressed_corrected,scaled_dressed,cost,ite_eq_right hn.ne',
    Complex.ofReal_one,one_smul]
  simp only [remainder,sum_sub_distrib, ← Finset.smul_sum]
  rw [edge_accum (fun i => activity i x),← weighted_eq,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_comm (credit u : ℂ)]
  abel

theorem sum_bill (hn : 0 < n) (z u : ℝ) {x : BellVec n} (hx : x 0 = 1) (y : BellVec n) :
    fluct (reduced z u n) x y =
      ∑ i : Rung n, ∑ a : Bool, bill z u i (i+lattice n a) x y := by
  rw [reduced,fluct_corrected _ _ hx,scaled_fluct,cost,ite_eq_right hn.ne',
    Complex.ofReal_one,one_smul]
  simp only [bill_eq,sum_sub_distrib, ← Finset.smul_sum]
  rw [edge_accum (fun i => hit i y),← number_eq,smul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_comm (credit u : ℂ)]

theorem equilibrium (hn : 0 < n) (hz : 0 < z) (hu : u ∈ Set.Ioc (0:ℝ) (1/2)) :
    let x := scaled z n (ratio u)
    weighted x + number (source z u n) =
      - ((u:ℂ) • stripVac (∑ i : Rung n, ∑ a : Bool, remainder z u i (i+lattice n a) x)) := by
  have ht := ratio_pos hu.1 hu.2
  let x := scaled z n (ratio u)
  have hx : x 0 = 1 := scaled_vac z n ht.le
  obtain ⟨e,he⟩ := exists_equation n ht
  have hw := congrArg stripVac
    (transformed_vac hx ((he.tilted hz).corrected (ratio_product ⟨hu.1.le,hu.2⟩)))
  have hR := sum_remainder hn z u x
  unfold reduced at hR
  rw [hR, map_add, map_smul,map_smul,stripVac_one,smul_zero,
    stripVac_of_zero (weighted_vac x),map_add,smul_add,add_comm (_ • _) (_ • _),← map_smul,← source_number hz] at hw
  have hm : number (source z u n) 0 = 0 := by simp
  rw [stripVac_of_zero hm,← add_assoc,add_eq_zero_iff_eq_neg] at hw
  exact hw

end Bilayer.Triplet
