module

public import Bilayer.Isolated.Ground
public import Bilayer.Isolated.Spin

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]


theorem occupation (e : Site P ≃ X) (u : Wave P) (i : Site P) :
    2 * hopping (convertWave e u) (e i) (e i) = mass u + mean u i := by
  rw [← sub_eq_iff_eq_add',← mass_eq e u,hopping,XY.ev,Complex.re_sum,mul_sum,XY.mass,
    mean,← sum_sub_distrib]
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (bits e) _ _ ?_
  intro τ
  rw [XY.number_action,show (bits e τ) i = τ (e i) from rfl]
  cases τ (e i) <;> simp [spin,Complex.conj_mul',← Complex.ofReal_pow,sq_eq]
  ring

theorem hopping_ground [Active P] (e : Site P ≃ X) {u : Wave P} (hu : Ground P u)
    (i j : Site P) :
    hopping (convertWave e u) (e i) (e j) =
      2 * (sublatticeSign i.2 * sublatticeSign j.2 * C u i j) := by
  by_cases hij : i = j
  · subst j
    have hm := occupation e u i
    rw [hu.1,mean_zero hu] at hm
    have h : sublatticeSign i.2 * sublatticeSign i.2 = 1 := by
      cases i.2 <;> norm_num [sublatticeSign]
    rw [h,C_diag hu.1]
    linarith
  have ht := hopping_convert e u hij
  rw [hu.1,swap_eq hu hij] at ht
  linear_combination ht / 2

theorem inBox_hop (ψ : XY.Wave (XY.Site L)) (x y : Cell) :
    (XY.corr (XY.inBox L ψ) x y).re =
      hopping ψ (XY.project L x) (XY.project L y) := by
  change (XY.ev ψ (XY.wordOp [(XY.project L x,true),(XY.project L y,false)])).re = _
  rw [XY.hop_word]; rfl

theorem inBox_both (ψ : XY.Wave (XY.Site L)) (x y : Cell) :
    XY.Square.joint (XY.inBox L ψ) x y =
      both ψ (XY.project L x) (XY.project L y) := by
  let i := XY.project L x
  let j := XY.project L y
  change (XY.ev ψ (XY.wordOp ([(i,true),(i,false)] ++ [(j,true),(j,false)]))).re = _
  rw [XY.wordOp_append,XY.hop_word,XY.hop_word]; rfl

def spinPair (u : Wave (plane n)) (x y : Cell) :=
  XY.Square.stagger x * XY.Square.stagger y * C u (index n (wrap n x)) (index n (wrap n y))

theorem inBox_checker (h : side n = L+3) {u : Wave (plane n)} (hu : Ground (plane n) u)
    (x y : Cell) :
    XY.Square.checkerCorr (XY.inBox L (liftWave h u)) x y = spinPair u x y := by
  have hv := diagonal_convert (sites h) u (index n (wrap n x)) (index n (wrap n y))
  rw [diagonal,sites_project,sites_project,mass_eq,hu.1] at hv
  rw [XY.Square.checkerCorr,inBox_both,inBox_hop,inBox_hop,spinPair,liftWave,hv]

theorem inBox_corr (h : side n = L+3) {u : Wave (plane n)} (hu : Ground (plane n) u)
    (x y : Cell) :
    (XY.corr (XY.inBox L (liftWave h u)) x y).re = 2 * spinPair u x y := by
  rw [inBox_hop,← sites_project h,← sites_project h,liftWave,hopping_ground _ hu,
    sign_project,sign_project,spinPair]

end Bilayer.Isolated
