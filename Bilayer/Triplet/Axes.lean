module

public import Bilayer.Triplet.Improved

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Covariance under the transposition of the two square-lattice axes -/

omit [DecidableEq R] in
theorem pull_ket (e : Equiv.Perm R) (k : Key R) :
    pull e (ket k) = ket (changeKey e.symm k) := by
  have he : changeKey e (changeKey e.symm k) = k := by
    funext i; simp [key_at]
  ext l
  have hi : changeKey e l = k ↔ l = changeKey e.symm k := by
    exact ⟨fun hl => (changeKey e).injective (hl.trans he.symm),fun h => h.symm ▸ he⟩
  simp only [pull_apply,ket_apply,hi]

theorem pull_edge (e : Equiv.Perm R) (i j : R) (x : Poly R) :
    pull e (edge i j x) = edge (e i) (e j) (pull e x) := by
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih]
  | scale c x ih => simp only [map_smul,ih]
  | basis k =>
    rw [pull_ket,edge_ket,edge_ket,edgeCol,edgeCol,map_smul,map_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun b _ => ?_
    have he : changeKey e.symm (writePair k i j a b) =
        writePair (changeKey e.symm k) (e i) (e j) a b := by
      funext l; simp [key_at,writePair,Equiv.symm_apply_eq]
    simp only [map_smul,pull_ket,he,key_at,Equiv.symm_apply_apply]

theorem pull_number (e : Equiv.Perm R) (x : Poly R) :
    pull e (number x) = number (pull e x) := by
  simp only [number_eq,map_sum,pull_hit]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [DecidableEq R] in
theorem pull_tilt (e : Equiv.Perm R) (z : ℝ) (x : Poly R) :
    pull e (tilt z x) = tilt z (pull e x) := by
  have he (k : Key R) : size (changeKey e k) = size k := by
    have hh : occ (changeKey e k) = (occ k).map e.symm.toEmbedding := by ext; simp [key_at]
    simp only [size,hh,card_map]
  ext k
  simp only [pull_apply,tilt_apply,he]

open Translation
variable {n : ℕ} {t z : ℝ}

def flipAxis (n : ℕ) : Equiv.Perm (Rung n) := Equiv.prodComm _ _

theorem flip_step (i : Rung n) (b : Bool) :
    flipAxis n (i + lattice n b) = flipAxis n i + lattice n (!b) := by cases b <;> rfl

theorem flip_plane (x : BellVec n) :
    pull (flipAxis n) (inPlane n x) = inPlane n (pull (flipAxis n) x) := by
  simp only [inPlane,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,pull_edge,flip_step]
  apply congrArg (fun y : BellVec n => (cost n : ℂ) • y)
  refine Fintype.sum_equiv (flipAxis n) _ _ fun i => ?_
  rw [Fintype.sum_bool,Fintype.sum_bool,add_comm]; rfl

theorem flip_scaled (z : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    pull (flipAxis n) (scaled z n t) = scaled z n t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨u,hu⟩ := exists_ground (box n t⁻¹)
  have he := branch_equation (inv_pos.mpr h) (n:=n) (u:=u) hu
  rw [scaled,pull_tilt]
  congr 1
  rw [← inv_inv t]
  refine branch_of_equation (inv_pos.mpr h) hu (by rw [inv_inv]; exact branch_vac n ht) ?_
  rw [Equation,← pull_number,← flip_plane,← map_smul,← map_add,he,map_smul]

def jointSize (z u : ℝ) (x : Poly R) (i j : R) :=
  total (joint i j x + deposit z u i j)

theorem jointSize_eq (hz : 0 < z) (u : ℝ) {i j : R} (h : i ≠ j)
    (e : Equiv.Perm R) {x : Poly R} (he : pull e x = x) :
    jointSize z u x i j = jointSize z u x (e i) (e j) := by
  rw [jointSize,← total_pull e, jointSize,joint,deposit,map_add,map_smul,pull_hit,pull_activity,
    he,seed_pull hz h]; rfl

def common (z u : ℝ) (x : BellVec n) := jointSize z u x 0 (0+lattice n false)

theorem common_eq (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) (i : Rung n) (b : Bool) :
    jointSize z u (scaled z n t) i (i + lattice n b) = common z u (scaled z n t) := by
  have he := jointSize_eq hz u (site_ne 0 b) _ (translated_scaled z ht i)
  simp only [Equiv.coe_addLeft,add_zero,← add_assoc] at he
  rw [← he,common]
  cases b
  · rfl
  have h := jointSize_eq hz u (site_ne 0 true) _ (flip_scaled z n ht)
  rw [flip_step,show flipAxis n 0 = 0 from rfl] at h
  exact h

end Bilayer.Triplet
