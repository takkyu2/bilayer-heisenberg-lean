module

public import Bilayer.Field.Rung

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype

open Isolated

def squares (v : Wave (plane n)) := ∑ r : Rung n, meanZ v (index n r)^2

theorem rung_trial (hv : mass v = 1) :
    Weak.rungSum (marshall (pair v)) ≤ ((Fintype.card (Rung n):ℝ) - squares v)/2 := by
  have h := sum_le_sum (s := univ) fun r _ => rung_down hv r
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact h

theorem trial (hg : 0 ≤ g) (hu : Ground (box n g) u) (hv : mass v = 1) :
    energy (box n g) u ≤ g * (((Fintype.card (Rung n):ℝ) - squares v)/2) +
      2 * energy (plane n) v := by
  let w : Wave (box n g) := marshall (pair v)
  have hw : mass w = 1 := (marshall_mass _).trans (pair_mass hv)
  apply (hu.2 w hw).trans
  rw [Weak.variational hg]
  exact add_le_add (mul_le_mul_of_nonneg_left (rung_trial hv) hg)
    ((marshall_energy _).trans_eq (pair_energy hv))

theorem box_total (hg : 0 ≤ g) (hn : n ≠ 0) :
    weight (box n g) = (Fintype.card (Rung n) : ℝ) * (4+g) := by
  have h : ∑ d, (box n g).w d = 4+g := by
    simp [box,cost,hn,Fin.sum_univ_succ, max_eq_left hg]
    ring
  rw [weight,h,sum_const,card_univ,nsmul_eq_mul]; rfl

theorem bound (hg : 0 ≤ g) (hn : n ≠ 0) (hu : Ground (box n g) u) (hv : mass v = 1) :
    -4 * binding u * (Fintype.card (Rung n):ℝ) ≤
      2 * energy (plane n) v - 2 * (Fintype.card (Rung n):ℝ) - g * squares v / 2 := by
  have hh := binding_eq hu.1
  rw [vol_cells,box_total hg hn] at hh
  change (Fintype.card (Rung n):ℝ) * 2 * binding u = _ at hh
  linarith only [hh,trial hg hu hv]

end Bilayer.Field
