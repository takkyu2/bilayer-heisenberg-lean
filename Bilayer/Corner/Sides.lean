module

public import Bilayer.Corner.Charge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Interchanging the two directions in a square -/

variable {D : Finset (Rung n)}

theorem sum_targets {V : Type} [AddCommMonoid V]
    (i j : Rung n) (D : Finset (Rung n)) (F : Rung n → V) :
    ∑ k ∈ targets i j D, F k =
      ∑ f ∈ D, if diag i j f = i then 0 else F (diag i j f) := by
  have h : targets i j D = (D.image (diag i j)).filter (· ≠ i) := by
    ext l; simp [targets,and_comm]
  rw [h,sum_filter,sum_image (diag_inj i j).injOn]
  exact sum_congr rfl fun l _ => by by_cases he : diag i j l = i <;> simp [he]

theorem sum_cross {V : Type} [AddCommMonoid V] (M : Finset (Rung n)) (i : Rung n)
    (F : Rung n → Rung n → V) :
    ∑ f ∈ links i \ M, ∑ k ∈ outside M i f, F f k =
      ∑ j ∈ links i ∩ M, ∑ k ∈ inside M i j, F (i-j+k) k := by
  simp only [outside,inside,sum_targets]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun f _ => ?_
  rw [diag_swap i f j,show i-j+diag i j f = f by unfold diag; abel]

theorem sum_sides {V : Type} [AddCommMonoid V] (M : Finset (Rung n)) (i : Rung n)
    (F G : Rung n → Rung n → V) :
    (∑ j ∈ links i ∩ M, ∑ k ∈ inside M i j, F j k) +
    (∑ f ∈ links i \ M, ∑ k ∈ outside M i f, G f k) =
      ∑ j ∈ links i ∩ M, ∑ k ∈ inside M i j, (F j k + G (i-j+k) k) := by
  rw [sum_cross M i G]
  simp only [sum_add_distrib]

theorem side_info (hj : j ∈ links i) (hk : k ∈ inside M i j) :
    i-j+k ∉ M ∧ i-j+k ≠ k ∧ k ≠ i ∧ j ≠ k := by
  obtain ⟨hki,hd⟩ := mem_erase.mp hk
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
  rw [show i-j+diag i j f = f by unfold diag; abel]
  refine ⟨(Finset.mem_sdiff.mp hf).2,?_,hki,link_ne (diag_link _ (Finset.mem_sdiff.mp hf).1)⟩
  rw [diag_swap]
  exact link_ne (diag_link f hj)

end Bilayer.Triplet.Cluster.Corner
