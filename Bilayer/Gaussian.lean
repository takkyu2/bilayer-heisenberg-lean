module

public import Bilayer.Gauge
public import Bilayer.Walls
public import Bilayer.Excitation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.RP
open Zigzag

open Translation Ward

/-! # Gaussian domination at finite volume, including zero rung coupling -/

variable {P : Period} {n : ℕ} {g : ℝ}

def work (d : Link P → ℝ) (v : Wave P) : ℝ :=
  ∑ e, (graph P).w e * (d e *
    (fieldMean v ((graph P).src e) + fieldMean v ((graph P).dst e)))

def price {P : Period} (d : Link P → ℝ) : ℝ :=
  ∑ e, (graph P).w e * (d e ^ 2 / 2)

theorem price_nonneg (P : Period) (d : Link P → ℝ) : 0 ≤ price (P:=P) d :=
  sum_nonneg fun e _ => mul_nonneg ((graph P).nn e) (by positivity)

theorem energy_sum (v : Wave P) :
    (∑ e, (graph P).w e * xxzEdge 1 v ((graph P).src e) ((graph P).dst e)) =
      physical 1 P v := by
  have h (i j : Site P) : xxzEdge 1 v i j = swapCost v i j / 2 - mass v / 4 := by
    simp only [xxzEdge,exchange_term,sub_self,zero_mul,add_zero,sum_sub_distrib,
      ← Finset.mul_sum,mass,swapCost]
    ring
  simp only [Fintype.sum_prod_type, h, graph, mul_sub, ← mul_div_assoc, sum_sub_distrib,
    ← sum_div, ← sum_mul, physical, one_mul, energy_eq_bonds, bonds, weight]

theorem realize_sum (P : Period) (v : Zigzag.Vector (Site P)) :
    physical 1 P (realize v) = objective (graph P) 1 0 v 0 := by
  rw [← energy_sum]
  simp [objective,graph,realize_edge]

theorem modulus_sum (P : Period) (d : Link P → ℝ) (v : Wave P) :
    objective (graph P) 1 0 (modulus v) d ≤
      physical 1 P v - work d v + price (P:=P) d * mass v := by
  rw [← energy_sum]
  unfold objective work price
  rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [mul_assoc _ _ (mass v), ← mul_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (modulus_cost ⟨zero_le_one,le_rfl⟩ v e.1 _ _) ((graph P).nn e)

theorem normalized {u v : Wave (box n g)} (hu : Ground (box n g) u) (hv : mass v = 1)
    (d : Link (box n g) → ℝ) :
    work d v ≤ (pairing v (excitation (box n g) u *ᵥ v)).re +
      price (P:=box n g) d * mass v := by
  obtain ⟨w,hw,h⟩ := real_domination ((modulus_norm v).trans hv) d
  rw [← realize_sum] at h
  have hl := ((ground_iff_physical zero_lt_one).mp hu).2 _ ((realize_mass w).trans hw)
  have h' := hl.trans (h.trans (modulus_sum _ d v))
  rw [excitation_residue, residue_self]
  unfold physical at h'
  rw [hu.1, hv] at h'
  rw [hv]
  linarith


theorem work_scale (d : Link P → ℝ) (v : Wave P) (z : ℂ) :
    work d (z • v) = ‖z‖^2 * work d v := by
  have he (i : Site P) : fieldMean (z • v) i = ‖z‖^2 * fieldMean v i := by
    simp only [fieldMean, Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow, ← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [work, work, mul_sum]
  exact sum_congr rfl fun e _ => by rw [he,he]; ring

theorem gaussian {u : Wave (box n g)} (hu : Ground (box n g) u)
    (d : Link (box n g) → ℝ) (v : Wave (box n g)) :
    work d v ≤ (pairing v (excitation (box n g) u *ᵥ v)).re +
      price (P:=box n g) d * mass v := by
  rcases (mass_nonneg v).eq_or_lt with he|hp
  · simp [mass_zero he.symm,work,fieldMean,mass]
  let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
  have h : ‖c‖ ^ 2 = (mass v)⁻¹ := by
    simp [c, sq_abs, Real.sq_sqrt hp.le, inv_pow]
  have hv : mass (c • v) = 1 := by rw [mass_scale,h,inv_mul_cancel₀ hp.ne']
  have hn := normalized hu hv d
  rw [work_scale,excitation_residue,residue_scale,mass_scale,h,mul_div_assoc,
    mul_left_comm (price _),← mul_add,mul_le_mul_iff_right₀ (inv_pos.mpr hp)] at hn
  rwa [excitation_residue]

theorem gaussian_t {u : Wave (box n g)} (hu : Ground (box n g) u)
    (d : Link (box n g) → ℝ) (v : Wave (box n g)) (t : ℝ) :
    t * work d v ≤ (pairing v (excitation (box n g) u *ᵥ v)).re +
      t^2 * price (P:=box n g) d * mass v := by
  have hw : work (fun e => t*d e) v = t * work d v := by
    rw [work,work,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hp : price (P:=box n g) (fun e => t*d e) = t^2 * price (P:=box n g) d := by
    rw [price,price,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hw, ← hp]
  exact gaussian hu _ _

end Bilayer.RP
