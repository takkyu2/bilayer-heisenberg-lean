module

public import Bilayer.Cluster.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # The centred pair and its error profile -/

def refPair (z u : ℝ) (n : ℕ) := -source z u n

def difference (z u : ℝ) (n : ℕ) (t : ℝ) :=
  cumulant (scaled z n t) + source z u n

def radius (z u : ℝ) (n : ℕ) (t : ℝ) := total (deviation z u n t 0)

theorem iso_deposit (z u : ℝ) (h : i ≠ j) : Isotropic (deposit z u i j) := by
  constructor
  · rw [deposit,seed,pairOp,adjusted_eq,map_smul,paint_tilt,paint_edge h,paint_tilt,paint_one]
  intro a
  rw [deposit,seed,pairOp,adjusted_eq,map_smul,reflect_tilt,reflect_edge a h,reflect_tilt,reflect_one]

theorem iso_source (z u : ℝ) (n : ℕ) : Isotropic (source z u n) := by
  constructor
  · simp only [source,map_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => (iso_deposit z u (site_ne i a)).1
  intro b
  simp only [source,map_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => (iso_deposit z u (site_ne i a)).2 b

theorem ref_control (z u : ℝ) (n : ℕ) : Control z u 0 0 (refPair z u n) := by
  have hs := iso_source z u n
  exact ⟨⟨by rw [refPair,map_neg,hs.1],fun a => by rw [refPair,map_neg,hs.2 a]⟩,
    fun i j _ => by simp [refPair]⟩

theorem ref_add (z u : ℝ) (n : ℕ) (t : ℝ) :
    refPair z u n + difference z u n t = cumulant (scaled z n t) := by
  rw [refPair,difference]; abel

variable {t : ℝ}

theorem deviation_site (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) (i : Rung n) :
    total (deviation z u n t i) = radius z u n t := by
  rw [radius, deviation,deviation,← total_pull (Equiv.addLeft i) (activity 0 _ + _),
    map_add,pull_activity,pull_hit,translated_scaled z ht,source_pull hz,
    show (Equiv.addLeft i) 0 = i by simp]

def jointSize (z u : ℝ) (x : BellVec n) (i j : Rung n) :=
  total (joint i j x + deposit z u i j)

theorem jointSize_eq (hz : 0 < z) (u : ℝ) {i j : Rung n} (h : i ≠ j)
    (e : Equiv.Perm (Rung n)) {x : BellVec n} (he : pull e x = x) :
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

theorem link_common (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) {i j : Rung n} (hj : j ∈ links i) :
    jointSize z u (scaled z n t) i j = common z u (scaled z n t) := by
  have h := link_ne hj
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change jointSize _ _ _ i (i - lattice n a) = _
    change i ≠ i - lattice n a at h
    rw [jointSize,joint_symm (scaled_vac z n ht),deposit_swap h]
    have he := common_eq hz u ht (i-lattice n a) a
    rw [sub_add_cancel] at he
    exact he
  exact common_eq hz u ht i a


theorem difference_profile (hn : 0 < n) (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) :
    Profile (difference z u n t) (radius z u n t) (common z u (scaled z n t)) := by
  have he (i : Rung n) : hit i (difference z u n t) = deviation z u n t i := by
    rw [difference,map_add,hit_cumulant (scaled_vac z n ht)]; rfl
  refine ⟨by simpa only [difference,one_smul] using
    (isotropic_ground z n ht).join (iso_source z u n) 1,
    fun i => by rw [he,deviation_site hz u ht],?_⟩
  intro i j hj
  rw [he,link_joint hn hz u t hj]
  exact link_common hz u ht hj

end Bilayer.Triplet.Cluster
