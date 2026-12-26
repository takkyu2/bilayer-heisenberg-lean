module

public import Bilayer.Layer.Gate

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY (Op adOp ladder_commute)
open XY.Square.Strand
open scoped Matrix.Norms.L2Operator

variable {S : Finset (Vertex n)} {A : Op (Vertex n)} {a : ℝ}

def startOf (d : Fin 5) (i : Vertex n) : Rung n :=
  if i.2 then i.1 + RP.displacement n d else i.1

theorem from_set (d : Fin 5) (q : Rung n) :
    q ∈ S.image (startOf d) ↔ Pole.touches (· ∈ S) (q,d) := by
  rw [mem_image]
  constructor
  · rintro ⟨⟨r,_|_⟩,hr,rfl⟩
    · exact Or.inl hr
    exact Or.inr (by simpa [lastSite,startOf] using hr)
  · rintro (h|h)
    · exact ⟨_,h,rfl⟩
    exact ⟨_,h,by simp [lastSite,startOf]⟩

theorem step_pack (hs : S.card ≤ k) (h : OnSites S A) (ha : ‖A‖ ≤ a)
    (e : Bond n) (he : Pole.touches (· ∈ S) e) :
    Pack (Vertex n) (k+1) a (adOp (Pole.term e) A) := by
  refine .atom (insert (firstSite e) (insert (lastSite e) S)) ?_ ?_ ((step_bound A e).trans ha)
  · rcases he with he|he
    · rw [insert_comm,insert_eq_of_mem he]
      exact (card_insert_le ..).trans (Nat.add_le_add_right hs _)
    rw [insert_eq_of_mem he]
    exact (card_insert_le ..).trans (Nat.add_le_add_right hs _)
  intro y hy b
  simp only [mem_insert,not_or] at hy
  have h₁ := joint_comm (fun t => ladder_commute hy.1 b t) (fun t => ladder_commute hy.2.1 b t)
  have h₂ := h y hy.2.2 b
  exact (h₁.mul_right h₂).sub_right (h₂.mul_right h₁)

theorem step_dir (hs : S.card ≤ k) (h : OnSites S A) (ha : ‖A‖ ≤ a)
    (d : Fin 5) :
    Pack (Vertex n) (k+1) ((box n g).w d * (k*a))
      (∑ q : Rung n, (amount g (q,d):ℂ) • adOp (Pole.term (q,d)) A) := by
  let T := S.image (startOf d)
  have hh : Pack (Vertex n) (k+1) (k*a)
      (∑ q : Rung n, adOp (Pole.term (q,d)) A) := by
    have hz : ∀ q ∈ univ, q ∉ T → adOp (Pole.term (q,d)) A = 0 := by
      intro q _ hq
      exact remote (S:=fun i => i ∈ S) (fun i hi b => (h _ hi b).symm)
        (mt (from_set d q).mpr hq)
    rw [← sum_subset (subset_univ T) hz]
    refine (Pack.sum (fun q hq => step_pack hs h ha (q,d) ((from_set d q).mp hq))).bound ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_image_le.trans hs)) ((norm_nonneg _).trans ha)
  have hv := hh.scale ((box n g).w d : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((box n g).nn d),Finset.smul_sum] at hv
  exact hv

end Bilayer.Layer
