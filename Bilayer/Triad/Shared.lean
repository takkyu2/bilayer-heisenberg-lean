module

public import Bilayer.Triad.Site

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

variable {i j a b d : Site P} {u : Wave P} {z : ℂ}

theorem mid_comm (v : Wave P) (h : Commute (scalar a b) (scalar i j)) :
    scalar a b (scalar i j v) = scalar i j (scalar a b v) := by
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,h.eq]

theorem shared (u : Wave P) (hb : a ≠ b) (hd : a ≠ d) (he : b ≠ d)
    (h : Commute (scalar a b) (scalar i j)) (g' : Commute (scalar a d) (scalar i j)) :
    prodR (scalar a b u) (scalar i j (scalar a d u)) = twoD u i j b d := by
  let v := scalar i j u
  have H := twoD_share hb hd he (u+v)
  unfold twoD oneD avg at H
  simp only [map_add,add_left,add_right] at H
  have h₁ := twoD_share hb hd he u
  have h₂ := twoD_share hb hd he v
  unfold twoD oneD avg at h₁ h₂
  rw [show scalar a b v = _ from mid_comm u h, show scalar a d v = _ from mid_comm u g',
    scalar_adj i j (scalar a b u) (scalar a d u),← scalar_adj b d u v,
    prodR_comm (scalar b d u) v] at H
  rw [show scalar a b v = _ from mid_comm u h, show scalar a d v = _ from mid_comm u g'] at h₂
  change _ = prodR v (scalar b d u)
  linarith only [H,h₁,h₂]

theorem repeated (u : Wave P) (hb : a ≠ b)
    (h : Commute (scalar a b) (scalar i j)) :
    prodR (scalar a b u) (scalar i j (scalar a b u)) =
      3 * oneD u i j - 2 * twoD u i j a b := by
  let v := scalar i j u
  have H := twoD_self hb (u+v)
  rw [← prodR_self] at H
  simp only [twoD,oneD,avg,map_add,add_left,add_right] at H
  have h₁ := twoD_self hb u
  have h₂ := twoD_self hb v
  rw [← prodR_self] at h₁ h₂
  unfold twoD oneD avg at h₁ h₂
  rw [prodR_comm v u,prodR_comm (scalar a b v) (scalar a b u),← scalar_adj a b u v,
    prodR_comm (scalar a b u) v] at H
  rw [← mid_comm u h]
  change prodR (scalar a b u) (scalar a b v) = 3 * prodR u v - 2 * prodR v (scalar a b u)
  linarith only [H,h₁,h₂]

end Bilayer.Dynamic.Triad
