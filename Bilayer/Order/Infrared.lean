module

public import Bilayer.Order.Adjacency

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Finite-volume infrared upper bound, in physical spin units -/

def intensity (u : Wave (box n g)) (p : Mode n) :=
  (mass (wave (ar p) u) + mass (wave (ai p) u)) / (4 * vol (box n g))

def flipM (p : Mode n) : Mode n := (p.1.swap,p.2)

def structureF (u : Wave (box n g)) (p : Mode n) :=
  (intensity u p + intensity u (flipM p))/2

theorem intensity_nn (u : Wave (box n g)) (p : Mode n) : 0 ≤ intensity u p :=
  div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (mul_pos (by norm_num) (vol_pos _)).le

theorem structureF_nn (u : Wave (box n g)) (p : Mode n) : 0 ≤ structureF u p :=
  div_nonneg (add_nonneg (intensity_nn _ _) (intensity_nn _ _)) (by norm_num)

theorem intensity_eq (u : Wave (box n g)) (p : Mode n) :
    4 * vol (box n g) * intensity u p =
    mass (wave (ar p) u) + mass (wave (ai p) u) :=
  mul_div_cancel₀ _ (mul_pos (by norm_num) (vol_pos _)).ne'

theorem basis_vol (g : ℝ) (p : Mode n) :
    (∑ i : Site (box n g), ar p i ^ 2) + (∑ i : Site (box n g), ai p i ^ 2) =
      vol (box n g) := by
  change (∑ i : Mode n, ar p i ^ 2) + (∑ i : Mode n, ai p i ^ 2) = (Fintype.card (Mode n) : ℝ)
  simp only [← sum_add_distrib,basis_norm,sum_const,card_univ,nsmul_eq_mul,mul_one]

def fsum (u : Wave (box n g)) (p : Mode n) :=
  ∑ d, (box n g).w d * (dirC u d * (1 + parityM p * dc p d))

theorem energy_sum (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (p : Mode n) :
    E u (wave (ar p) u) + E u (wave (ai p) u) = 4 * vol (box n g) * fsum u p := by
  erw [energy_rule hg hu,energy_rule hg hu,← sum_add_distrib]
  simp only [← mul_add,basis_edge_sq]
  rw [Fintype.sum_prod_type,sum_comm,fsum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [← sum_mul,← mul_sum,dirC]
  field_simp [(vol_pos (box n g)).ne']

theorem fsum_pair (hn : 0 < n) (hg : 0 ≤ g) (u : Wave (box n g)) (p : Mode n) :
    fsum u p + fsum u (flipM p) = 2 * ((4 + 4*zeta p)*planeC u +
      g * (1 + parityM p)*rungC u) := by
  simp only [fsum,dc_eq,Fin.sum_univ_five,flipM,Prod.fst_swap,Prod.snd_swap,planeC,horiz,vert,
    rungC,parityM,zeta,gamma,show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = 1 from ite_eq_right hn.ne',
    show (box n g).w 2 = 1 from ite_eq_right hn.ne',
    show (box n g).w 3 = 1 from ite_eq_right hn.ne',
    show (box n g).w 4 = 1 from ite_eq_right hn.ne']
  simp
  ring

theorem ir_linear (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (p : Mode n) (t : ℝ) :
    4 * t * lambda g p * intensity u p ≤ 4 * fsum u p + t^2 * lambda g p / 2 := by
  have h := add_le_add
    (probed (ar p) (EigenMode.laplace hn hg (ar_eigen p)) hu t)
    (probed (ai p) (EigenMode.laplace hn hg (ai_eigen p)) hu t)
  apply le_of_mul_le_mul_left _ (vol_pos (box n g))
  linear_combination h + t * lambda g p * (intensity_eq u p) +
    energy_sum hg hu p + t^2 * lambda g p / 2 * (basis_vol g p)

@[simp] theorem flip_zeta (p : Mode n) : zeta (flipM p) = zeta p := by
  simp [zeta,flipM,parityM,gamma,add_comm]
@[simp] theorem flip_parity (p : Mode n) : parityM (flipM p) = parityM p := rfl
@[simp] theorem flip_lambda (g : ℝ) (p : Mode n) : lambda g (flipM p) = lambda g p := by
  rw [lambda,flip_zeta,flip_parity,lambda]

theorem infrared (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) (p : Mode n) :
    2 * lambda g p * structureF u p ^ 2 ≤
      (4+4*zeta p) * planeC u + g * (1+parityM p) * rungC u := by
  have h := add_le_add (ir_linear hn hg hu p (4*structureF u p))
    (ir_linear hn hg hu (flipM p) (4*structureF u p))
  rw [flip_lambda] at h
  unfold structureF at *
  linear_combination h / 8 + fsum_pair hn hg u p / 2

end Bilayer.Order
