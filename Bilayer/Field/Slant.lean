module

public import Bilayer.Field.Site
public import Bilayer.Field.Line

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype

open Isolated SquareBand.Film

theorem source_eq (φ : XY.Wave (XY.Site L)) :
    (XY.ev φ (loadGrid L (source (L+3) (L+3)))).re = ∑ i, z φ i := by
  simp only [source,map_sum,XY.ev_sum,Complex.re_sum,(load_spin _ _).1,z,Fintype.sum_prod_type]
  rfl

theorem price_source (h : side n = L+3) (hg : 0 ≤ g) (φ : XY.Wave (XY.Site L))
    (v : Wave (plane n)) (hz : ∀ r : Rung n, z φ (transport h r) ^ 2 = meanZ v (index n r)^2) :
    tilt g * (XY.ev φ (loadGrid L (source (L+3) (L+3)))).re ≤
      g * squares v / 2 + g * (6785 / 10000)^2 / 2 * (Fintype.card (Rung n):ℝ) := by
  have hd (r : Rung n) :
      tilt g * z φ (transport h r) ≤ g * meanZ v (index n r)^2 / 2 + g * (6785/10000)^2 / 2 := by
    rw [← hz,tilt]
    linarith only [mul_nonneg hg (sq_nonneg (z φ (transport h r) - 6785/10000))]
  have he := sum_le_sum (s := univ) fun r _ => hd r
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum] at he
  rw [source_eq,← Equiv.sum_comp (transport h).toEquiv (z φ),mul_comm (g * (6785/10000)^2 / 2)]
  exact he

theorem normalized (h : side n = L+3) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (φ : XY.Wave (XY.Site L)) (hφ : XY.mass φ = 1) :
    (-4 * binding u - g * (6785/10000)^2/2) * (L+3:ℝ)^2 ≤
      (XY.ev φ (loadGrid L (closed (coef (1/2) 1) (L+3) - tilt g • source (L+3) (L+3)))).re := by
  obtain ⟨v,hv,he,hz⟩ := z_energy h φ hφ
  have hn : n ≠ 0 := by unfold side at h; omega
  have hx : (L+3:ℝ)^2 = (Fintype.card (Rung n):ℝ) := by rw [card_rungs,h]; push_cast; rfl
  rw [map_sub,XY.ev_sub,load_scale,XY.ev_smul,Complex.sub_re,he,Complex.re_ofReal_mul,hx]
  linarith only [bound hg hn hu hv,price_source h hg φ v hz]

end Bilayer.Field
