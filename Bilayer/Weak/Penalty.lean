module

public import Bilayer.Weak.Score

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {η : XY.State} {F : Finset Cell} {a : ℝ}

/-! # A finite energy penalty, uniform in the size of the plane -/

abbrev value := XY.Square.densityEnergy (1/2) 1 2

theorem minimal_of_close {L : ℕ → ℕ} {ψ ξ : ∀ n, XY.Wave (XY.Site (L n))}
    (hL : Tendsto L atTop atTop) (hψ : ∀ n, XY.mass (ψ n) = 1)
    (hξ : ∀ n, XY.Square.Ground (1/2) 1 2 (L n) (ξ n))
    (hη : Tendsto (fun n => XY.averaged (L n) (ψ n)) atTop (𝓝 η))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n, value (XY.averaged (L n) (ψ n)) ≤ value (XY.averaged (L n) (ξ n)) + r n) :
    XY.Square.Minimizes (1/2) 1 2 η := by
  refine ⟨XY.averaged_limit hL hψ hη,fun ω hω => ?_⟩
  have he := (XY.Square.continuous_densityEnergy (1/2) 1 2).continuousAt.tendsto.comp hη
  have hv := (XY.Square.boundary_zero (1/2) 1).comp hL
  have hp := le_of_tendsto_of_tendsto he ((tendsto_const_nhds.add hv).add hr)
    (Eventually.of_forall fun n => (h n).trans (add_le_add ((hξ n).comparison hω) le_rfl))
  simpa using hp

theorem signed_penalty {r : ℝ}
    (ha : ∀ η, XY.Square.Minimizes (1/2) 1 2 η → a < r * score F η) :
    ∃ m : ℕ, 0 < m ∧ ∀ L ≥ m, ∀ ψ ξ : XY.Wave (XY.Site L), XY.mass ψ = 1 →
      XY.Square.Ground (1/2) 1 2 L ξ →
      a ≤ r * score F (XY.averaged L ψ) +
        m * (value (XY.averaged L ψ) - value (XY.averaged L ξ)) := by
  by_contra! hn
  choose L hL ψ ξ hp hg hbad using fun n : ℕ => hn (n+1) (Nat.succ_pos n)
  have hL' : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hL n)) tendsto_id
  obtain ⟨η,_,u,hu,hη⟩ := XY.bounded_compact.tendsto_subseq
    (x:=fun n => XY.averaged (L n) (ψ n)) (fun n => XY.averaged_bound (hp n))
  have ht := ((continuous_const (y:=r)).mul (continuous_score F)).continuousAt.tendsto.comp hη
  have hpos (n : ℕ) : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hseq : Tendsto (fun n => ((u n + 1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ (u n)) hu.tendsto_atTop)
  have hm := minimal_of_close (ψ:=fun n => ψ (u n)) (ξ:=fun n => ξ (u n))
    (hL'.comp hu.tendsto_atTop) (fun _ => hp _) (fun _ => hg _) hη
    ((tendsto_const_nhds (x:=a) |>.sub ht).div_atTop hseq) (fun n => by
      simp only [Function.comp_apply,Pi.mul_apply]
      rw [← sub_le_iff_le_add',le_div_iff₀ (hpos _)]
      linarith [hbad (u n)])
  apply (ha η hm).not_ge
  refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have he : value (XY.averaged (L (u n)) (ξ (u n))) ≤
      value (XY.averaged (L (u n)) (ψ (u n))) := by
    rw [value,XY.Square.averaged_energy,XY.Square.averaged_energy]
    exact div_le_div_of_nonneg_right ((hg _).2 _ (hp _)) (XY.volume_pos _).le
  exact (le_add_of_nonneg_right (mul_nonneg (hpos (u n)).le (sub_nonneg.mpr he))).trans
    (hbad (u n)).le

theorem penalty (h : Detection) (hF : F.Nonempty) (ha : a < 81/10000) :
    ∃ m : ℕ, 0 < m ∧ ∀ L ≥ m, ∀ ψ ξ : XY.Wave (XY.Site L), XY.mass ψ = 1 →
      XY.Square.Ground (1/2) 1 2 L ξ →
      a ≤ score F (XY.averaged L ψ) +
        m * (value (XY.averaged L ψ) - value (XY.averaged L ξ)) := by
  simpa only [one_mul] using signed_penalty (a:=a) (r:=1) (F:=F)
    (fun _ hm => by rw [one_mul]; exact ha.trans_le (score_bound h hF hm))

end Bilayer.Weak
