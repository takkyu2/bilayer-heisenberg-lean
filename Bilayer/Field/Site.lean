module

public import Bilayer.Field.Pairing
public import Bilayer.Field.Rotate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype

open Isolated SquareBand.Film

def z (φ : XY.Wave (XY.Site L)) (i : XY.Site L) := (XY.ev φ (XY.pauliZ i)).re

theorem z_convert (h : side n = L+3) (v : Wave (plane n)) (r : Rung n) :
    z (liftWave h v) (transport h r) = -meanZ v (index n r) := by
  rw [← sites_index,z,XY.pauliZ,XY.ev_sub,XY.ev_one,XY.ev_smul,Complex.sub_re,
    Complex.ofReal_re,liftWave,meanZ,← sum_neg_distrib]
  simp only [XY.mass,XY.ev,Complex.re_sum,show ∀ z : ℂ, ((2:ℂ)*z).re = 2*z.re from
    fun z => by simp [Complex.mul_re],Finset.mul_sum,← sum_sub_distrib,XY.number_action]
  refine @Fintype.sum_equiv _ _ ℝ ?_ ?_ _ (bits (sites h)) _ _ ?_
  intro τ
  rw [sq_eq]
  change _ = -(‖v (bits (sites h) τ)‖^2 * spin (τ (sites h (index n r))))
  cases τ (sites h (index n r)) <;>
    simp [spin,Complex.conj_mul',← Complex.ofReal_pow,sq_eq]; ring

theorem z_energy (h : side n = L+3) (φ : XY.Wave (XY.Site L)) (hφ : XY.mass φ = 1) :
    ∃ v : Wave (plane n), mass v = 1 ∧
      (XY.ev φ (loadGrid L (closed (coef (1/2) 1) (L+3)))).re =
        2 * energy (plane n) v - 2 * (Fintype.card (Rung n):ℝ) ∧
      ∀ r : Rung n, z φ (transport h r) ^ 2 = meanZ v (index n r)^2 := by
  have he : Even (L+3) := by rw [← h,side]; exact even_two_mul _
  have ht : (0:ℝ) ≤ 1/2 := by norm_num
  obtain ⟨ψ,hψ,hE,hz⟩ := XY.Square.Bath.gauge_local he (frame ht zero_le_one)
    (t:=1/2) (K:=1) rfl rfl rfl φ
  obtain ⟨v,rfl⟩ := onto (sites h) ψ
  have hv : mass v = 1 := (mass_eq _ _).symm.trans (hψ.trans hφ)
  refine ⟨v,hv,?_,fun r => ?_⟩
  · have hs : XY.volume L = (Fintype.card (Rung n):ℝ) := by
      rw [XY.volume_eq,card_rungs,h]; push_cast; rfl
    rw [load_closed ht zero_le_one,← hE,XY.Square.Mirror.bare_energy _ _ (hψ.trans hφ),
      hs,mul_one]
    erw [scale_identity h v,hv]
    ring
  · rw [← neg_sq (meanZ v _),← z_convert h v r]
    exact (hz _).symm

end Bilayer.Field
