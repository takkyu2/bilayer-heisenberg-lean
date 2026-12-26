module

public import Bilayer.Isolated.Average

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]


set_option maxHeartbeats 1500000 in
theorem product_corr {u : Wave (plane n)} (hu : Ground (plane n) u)
    {w : Wave (box n 0)} (hw : Ground (box n 0) w) (x y : Cell) :
    corr (localState (box n 0) w) x y = spinPair u x y / 2 := by
  obtain ⟨c,hc,rfl⟩ := zero_product hu hw
  rw [corr_local,spinPair,div_eq_iff (by norm_num : (16:ℝ) ≠ 0)]
  have ht := double_sum u hu (index n (wrap n x)) (index n (wrap n y))
    (XY.Square.stagger x) (XY.Square.stagger y)
  refine Eq.trans ?_ (ht.trans (by ring))
  symm
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (splitConfig n).symm _ _ ?_
  rintro ⟨σ,τ⟩
  change _ = ‖c * tensor u u (combine σ τ)‖^2 *
    (stagger (box n 0) (combine σ τ) x * stagger (box n 0) (combine σ τ) y)
  rw [tensor_apply,norm_mul,hc,one_mul,norm_mul,mul_pow,stagger_eq,stagger_eq]

theorem compare (h : side n = L+3) {u : Wave (plane n)} (hu : Ground (plane n) u)
    {w : Wave (box n 0)} (hw : Ground (box n 0) w) (x y : Cell) :
    XY.Square.checkerCorr (XY.inBox L (liftWave h u)) x y =
      2 * corr (localState (box n 0) w) x y ∧
    (XY.corr (XY.inBox L (liftWave h u)) x y).re =
      4 * corr (localState (box n 0) w) x y := by
  rw [inBox_checker h hu,inBox_corr h hu,product_corr hu hw]
  constructor <;> ring

end Bilayer.Isolated
