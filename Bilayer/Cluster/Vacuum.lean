module

public import Bilayer.Cluster.Affine

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # The finite radial identity at the true ground state -/

def vacuumColumn (z : ℝ) (C : BellVec n) :=
  ∑ i, ∑ a : Bool, dressed (pairOp z i (i+lattice n a)) (jet i (i+lattice n a) C) 1

def residual (g z : ℝ) (C : BellVec n) :=
  stripVac ((g:ℂ) • number C + vacuumColumn z C)

def integral (z u : ℝ) (C Y : BellVec n) :=
  (1/6:ℂ) • (column z u C Y + (4:ℂ) • column z u (C+(1/2:ℂ) • Y) Y + column z u (C+Y) Y)

variable {g : ℝ}

theorem simpson_pair (hz : 0 < z) (i j : Rung n) (u : ℝ) (C Y : BellVec n) :
    dressed (pairOp z i j) (jet i j (C+Y)) 1 - dressed (pairOp z i j) (jet i j C) 1 =
    (credit u:ℂ) • (hit i Y + hit j Y) +
    (1/6:ℂ) • (bill z u i j (jet i j C) Y + (4:ℂ) • bill z u i j (jet i j (C+(1/2:ℂ) • Y)) Y +
      bill z u i j (jet i j (C+Y)) Y) := by
  rw [simpson (pair_local hz i j)]
  simp only [bill_eq]; module

theorem vacuum_sub (hz : 0 < z) (u : ℝ) (C Y : BellVec n) :
    vacuumColumn z (C+Y) - vacuumColumn z C =
      ((4*credit u:ℝ):ℂ) • number Y + integral z u C Y := by
  rw [vacuumColumn,vacuumColumn]
  simp only [← sum_sub_distrib,simpson_pair hz _ _ u]
  simp only [sum_add_distrib,← Finset.smul_sum]
  have he := edge_accum (fun i => hit i Y)
  simp only [sum_add_distrib] at he
  rw [he,← number_eq,smul_smul,mul_comm (credit u:ℂ),
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [integral,column,LinearMap.sum_apply]

theorem residual_diff (hz : 0 < z) (g u : ℝ) (C Y : BellVec n) :
    residual g z (C+Y) - residual g z C =
      ((g+4*credit u:ℝ):ℂ) • number Y + stripVac (integral z u C Y) := by
  have ht : number Y 0 = 0 := by simp
  rw [residual,residual,← map_sub,map_add (number (R:=Rung n)),smul_add,
    ← sub_add_cancel (vacuumColumn z (C+Y)) (vacuumColumn z C),vacuum_sub hz u]
  rw [show ∀ a b c d e : BellVec n, a + b + (c + d + e) - (a + e) = (b + c) + d
      from fun _ _ _ _ _ => by abel]
  rw [← add_smul,map_add,map_smul,stripVac_of_zero ht,Complex.ofReal_add]

theorem residual_ground (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) :
    residual g z (cumulant (scaled z n g⁻¹)) = 0 := by
  let X := scaled z n g⁻¹
  have hx : X 0 = 1 := scaled_vac z n (inv_pos.mpr hg).le
  have h : vacuumColumn z (cumulant X) = dressed (adjusted z (inPlane n)) X 1 := by
    rw [scaled_dressed,Bilayer.cost,ite_eq_right hn.ne',Complex.ofReal_one,one_smul]
    simp only [vacuumColumn,dressed_jet (pair_local hz _ _) hx]
  obtain ⟨e,he⟩ := exists_equation n (inv_pos.mpr hg)
  have hm := congrArg stripVac (transformed_vac hx (he.tilted hz))
  rw [map_smul,stripVac_one,smul_zero] at hm
  change residual g z (cumulant X) = 0
  rw [residual,h,number_cumulant hx]
  have hg' : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hh := congrArg (fun w : BellVec n => (g:ℂ) • w) hm
  rw [← map_smul,smul_add,smul_smul,Complex.ofReal_inv,mul_inv_cancel₀ hg',one_smul,smul_zero] at hh
  exact hh

theorem radial (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hg : 0 < g)
    (C Y : BellVec n) (hy : C + Y = cumulant (scaled z n g⁻¹)) :
    (g+4*credit u) * total (number Y) ≤ total (residual g z C) + total (integral z u C Y) := by
  have he := residual_diff hz g u C Y
  rw [hy,residual_ground hn hz hg,zero_sub] at he
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have hd := total_sub (-residual g z C) (stripVac (integral z u C Y))
  rw [total_neg,he,add_sub_cancel_right,total_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hd
  exact hd.trans (add_le_add le_rfl (total_strip _))

end Bilayer.Triplet.Cluster
