module

public import Bilayer.Cluster.Vacuum
public import Bilayer.Cluster.Bridge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Exact average degree of a symmetric deviation -/

def Profile (Y : BellVec n) (r b : ℝ) : Prop :=
  Isotropic Y ∧ (∀ i, total (hit i Y) = r) ∧
    ∀ i, ∀ j ∈ links i, total (hit j (hit i Y)) = b

variable {C Y : BellVec n} {r b : ℝ} {t : ℝ}

theorem isotropic_of_hit {R : Type} [Fintype R] [DecidableEq R] {x : Poly R}
    (h : ∀ i, Isotropic (hit i x)) : Isotropic x := by
  have he (W : Op R) (hv : W x 0 = x 0)
      (ha : ∀ i, hit i (W x) = hit i x) : W x = x := by
    ext k
    by_cases hk : k = 0
    · rwa [hk]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show occ k ≠ ∅ by simpa)
    have hx := congrArg (fun w : Poly R => w k) (ha i)
    simpa only [hit_apply,hi,↓reduceIte] using hx
  refine ⟨he paint (paint_vac _) (fun i => ?_),
    fun a => he (reflect a) (reflect_vac _ _) (fun i => ?_)⟩
  · rw [← paint_hit,(h i).1]
  rw [← reflect_hit,(h i).2 a]

theorem isotropic_ground (z : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    Isotropic (cumulant (scaled z n t)) := by
  apply isotropic_of_hit
  intro i
  rw [hit_cumulant (scaled_vac z n ht)]
  exact ⟨by rw [paint_activity,paint_scaled z n ht], fun a => by
    rw [reflect_activity,even_scaled z n ht a]⟩

theorem Isotropic.join (hc : Isotropic C) (hy : Isotropic Y) (a : ℂ) :
    Isotropic (C + a • Y) :=
  ⟨by rw [map_add,map_smul,hc.1,hy.1], fun b => by rw [map_add,map_smul,hc.2 b,hy.2 b]⟩

theorem Profile.total_number_eq' (hy : Profile Y r b) :
    total (number Y) = (Fintype.card (Rung n) : ℝ) * r := by
  rw [total_number_eq]
  simp [hy.2.1]

theorem Profile.contacts_eq (hy : Profile Y r b) (hn : 0 < n) :
    contacts Y = (Fintype.card (Rung n) : ℝ) * (4*b) := by
  have he (i : Rung n) : (∑ j ∈ links i, total (hit j (hit i Y))) = 4*b := by
    rw [sum_congr rfl (fun j hj => hy.2.2 i j hj),sum_const,link_count hn,nsmul_eq_mul]
    norm_num
  simp [contacts,he]

theorem Profile.range (hy : Profile Y r b) : b ∈ Set.Icc (0:ℝ) r := by
  have h := hy.2.2 0 _ (link_add 0 false)
  exact ⟨(total_nonneg _).trans_eq h,
    h.ge.trans ((total_hit _ _).trans_eq (hy.2.1 _))⟩

theorem Profile.control (hy : Profile Y r b) (hc : Control z u A B C) (ht : 0 ≤ t) :
    Control z u (A+t*(r-b)) (B+t*b) (C + (t:ℂ) • Y) := by
  refine ⟨hc.1.join hy.1 _,?_⟩
  intro i j hj
  have he : total (away j (hit i Y)) = r-b := by
    rw [← hy.2.1 i,total_split j (hit i Y),hy.2.2 i j hj,add_sub_cancel_right]
  rw [add_right_comm,map_add (hit i),map_smul (hit i),map_add (away j),map_smul (away j),
    map_add (hit j),map_smul (hit j)]
  have hh (X : BellVec n) : total ((t:ℂ) • X) = t * total X := by
    rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  exact ⟨(total_add _ _).trans (add_le_add (hc.2 i j hj).1 (by rw [hh,he])),
    (total_add _ _).trans (add_le_add (hc.2 i j hj).2 (by rw [hh,hy.2.2 i j hj]))⟩

theorem Profile.terminal (hy : Profile Y r b) (hc : Control z u A B C) :
    Control z u (A+(r-b)) (B+b) (C+Y) := by
  simpa only [one_mul,Complex.ofReal_one,one_smul] using hy.control hc (show (0:ℝ) ≤ 1 by norm_num)

end Bilayer.Triplet.Cluster
