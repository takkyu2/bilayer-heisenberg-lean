module

public import Bilayer.Diagram.Packed
public import Bilayer.Cluster.Curve

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Symmetry and continuity of the error along the inverse coupling axis -/

variable {n D m : ℕ} {g z t : ℝ} {A : Series} {Y : BellVec n}

theorem centre_iso (hz : 0 < z) (t : ℝ) (n : ℕ) (A : Series) :
    Isotropic (centre n z t A) := by
  induction A with
  | nil => simp [centre,Isotropic,EvenColors]
  | cons a A ih =>
    rw [centre,calc_cons,map_add,add_comm,Layer.val,map_smul]
    exact ih.join (copies_iso hz _ _) _

def sizeAt (n : ℕ) (z : ℝ) (A : Series) (t : ℝ) :=
  total (activity 0 (scaled z n (48*t)) - hit 0 (centre n z t A))

def delta (n : ℕ) (z : ℝ) (A : Series) (t : ℝ) :=
  cumulant (scaled z n (48*t)) - centre n z t A

theorem regular_profile (hy : Isotropic Y)
    (he : ∀ i b, pull (place i b) (hit 0 Y) = hit i Y) :
    Profile Y (total (hit 0 Y)) (total (hit (ex n) (hit 0 Y))) := by
  refine ⟨hy,fun i => by rw [← he i false,total_pull],?_⟩
  have hf (i : Rung n) (b : Bool) :
      total (hit (i+lattice n b) (hit i Y)) = total (hit (ex n) (hit 0 Y)) := by
    rw [← total_pull (place i b) (hit (ex n) _),pull_hit,he,place_ex]
  intro i j hj
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change total (hit (i-lattice n a) (hit i Y)) = _
    rw [hit_comm]
    simpa using hf (i-lattice n a) a
  exact hf i a

theorem centre_profile (hz : 0 < z) (n : ℕ) (A : Series) (t : ℝ) :
    Profile (centre n z t A) (total (hit 0 (centre n z t A)))
      (total (hit (ex n) (hit 0 (centre n z t A)))) := by
  apply regular_profile (centre_iso hz t n A)
  intro i b
  rw [pull_hit,place_zero,centre,invariant_copies _ i b]

theorem real_profile (hz : 0 < z) (ht : 0 ≤ t) (n : ℕ) (A : Series) :
    Profile (delta n z A t) (sizeAt n z A t)
      (total (hit (ex n) (hit 0 (delta n z A t)))) := by
  have ht' : 0 ≤ 48*t := by positivity
  have he : sizeAt n z A t = total (hit 0 (delta n z A t)) := by
    rw [delta,map_sub,hit_cumulant (scaled_vac z n ht'),sizeAt]
  rw [he]
  apply regular_profile
  · simpa only [neg_one_smul,sub_eq_add_neg,delta] using
      (isotropic_ground z n ht').join (centre_iso hz t n A) (-1)
  intro i b
  have hs : pull (place i b) (scaled z n (48*t)) = scaled z n (48*t) := by
    cases b
    · exact translated_scaled z ht' i
    change pull ((flipAxis n).trans (Equiv.addLeft i)) _ = _
    rw [← pull_comp,flip_scaled _ _ ht',translated_scaled z ht']
  rw [delta,map_sub,map_sub,map_sub,hit_cumulant (scaled_vac z n ht'),
    hit_cumulant (i:=i) (scaled_vac z n ht'),pull_activity,pull_hit,hs,place_zero,
    centre,invariant_copies _ i b]

theorem centre_cont (z : ℝ) (n : ℕ) (A : Series) :
    Continuous (fun t => centre n z t A) := by
  induction A with
  | nil => simp [centre,continuous_const]
  | cons a A ih =>
    simp only [centre,calc_cons,Layer.val,map_add,map_smul]
    apply Continuous.add _ ih
    fun_prop

theorem size_cont (z : ℝ) (n : ℕ) (A : Series) (T : ℝ) :
    ContinuousOn (sizeAt n z A) (Set.Icc (0:ℝ) T) := by
  have hm : Set.MapsTo (fun t : ℝ => 48*t) (Set.Icc 0 T) (Set.Icc 0 (48*T)) :=
    fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact continuous_total.comp_continuousOn (((continuous_activity 0).comp_continuousOn
    ((scaled_continuous z n (48*T)).comp (by fun_prop) hm)).sub
      (((continuous_hit 0).comp (centre_cont z n A)).continuousOn))

theorem size_start (hw : within m A) (n : ℕ) (z : ℝ) : sizeAt n z A 0 = 0 := by
  have he : calcSum n z 0 A = 0 := by
    simp only [within,List.all_eq_true,decide_eq_true_eq] at hw
    induction A with
    | nil => simp
    | cons a A ih =>
      simp only [List.forall_mem_cons] at hw
      rw [calc_cons,ih hw.2,Layer.val,Complex.ofReal_zero,zero_pow hw.1.1.ne',zero_smul,zero_add]
  simp [sizeAt,centre,he,activity]

end Bilayer.Triplet.Cluster.Diagram
