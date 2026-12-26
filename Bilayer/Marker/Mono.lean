module

public import Bilayer.Marker.Segment

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

theorem standard_mono (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (ha : 0 ≤ A) (hb : 0 ≤ B) {a : ℝ} (he : A ≤ a) (d : ℕ) (hd : d ≤ 3) :
    standard z u A B d ≤ standard z u a B d := by
  have hq := q_pos hz
  have hp := stake_nonneg hz hu
  have hf := (Spin.factor_le hu hu').1
  have hr : 0 ≤ 4-((d+1:ℕ):ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast (by omega : d+1 ≤ 4))
  have ha' := ha.trans he
  unfold standard tariff singleMax room dropPair
  gcongr

theorem Prepaid.enlarge {R : ℝ} {f : ℕ → ℝ}
    (hc : Prepaid z u v A B R f C) (hn : 0 < n) (hz : 0 < z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : r ≤ R) :
    Prepaid z u v (A+(R-r)) B r f C := by
  have he := le_add_of_nonneg_right (a:=A) (sub_nonneg.mpr hr)
  refine ⟨hc.1.enlarge he le_rfl,fun i j hj => ⟨(hc.2 i j hj).1,?_⟩⟩
  intro M hm
  have hd := degree_le hn (insert j M) i
  rw [degree_insert hj hm] at hd
  dsimp only
  rw [add_assoc A,sub_add_cancel]
  have ht := (hc.2 i j hj).2 M hm
  dsimp only at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by have := q_pos hz; positivity))
  exact sub_le_sub (sub_le_sub (sub_le_sub
    (standard_mono hz hu hu' ha hb he _ (by omega)) le_rfl) le_rfl) le_rfl

end Bilayer.Triplet.Cluster.Marker
