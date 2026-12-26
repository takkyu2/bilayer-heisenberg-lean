module

public import Bilayer.Order.Infrared

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Fourier inversion for shifted two-point functions -/

theorem wave_mass (u : Wave P) (a : Site P → ℝ) :
    mass (wave a u) = 4 * ∑ i, ∑ j, C u i j * (a i * a j) := by
  rw [wave,diagonal_mass]
  simp only [mode,sq,sum_mul,mul_sum]
  rw [sum_comm]
  simp only [C_eq,div_mul_eq_mul_div,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  ring

def kernel (p i j : Mode n) := ar p i * ar p j + ai p i * ai p j

def shifted (u : Wave (box n g)) (f h : Mode n → Mode n) (p : Mode n) :=
  (∑ i : Mode n, ∑ j : Mode n, C u i j * kernel p (f i) (h j)) / vol (box n g)

theorem shifted_id (u : Wave (box n g)) (p : Mode n) :
    shifted u id id p = intensity u p := by
  have h := intensity_eq u p
  erw [wave_mass,wave_mass] at h
  change 4 * vol (box n g) * intensity u p =
      4 * (∑ i : Mode n, ∑ j : Mode n, C u i j * (ar p i * ar p j)) +
      4 * (∑ i : Mode n, ∑ j : Mode n, C u i j * (ai p i * ai p j)) at h
  simp only [shifted,kernel,id_eq,mul_add,sum_add_distrib]
  apply (div_eq_iff (vol_pos _).ne').mpr
  linarith

theorem sum3 {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (f : A → B → D → ℝ) :
    (∑ a, ∑ b, ∑ d, f a b d) = ∑ b, ∑ d, ∑ a, f a b d := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem shifted_sum (u : Wave (box n g)) {f h : Mode n → Mode n}
    (hf : Function.Involutive f) (hh : Function.Involutive h) :
    ∑ p, shifted u f h p = ∑ i : Mode n, C u (f i) (h i) := by
  unfold shifted
  rw [← sum_div,sum3]
  simp only [← mul_sum,kernel,basis_orth]
  apply (div_eq_iff (vol_pos _).ne').mpr
  rw [sum_mul]
  refine Fintype.sum_equiv (hf.toPerm) _ _ fun i => ?_
  have ht (j : Mode n) : f i = h j ↔ j = h (f i) :=
    ⟨fun he => by rw [he,hh],fun he => by rw [he,hh]⟩
  simp only [ht,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Function.Involutive.coe_toPerm]
  erw [hf i]
  rfl

def hop (g : ℝ) (d : Fin 5) (i : Mode n) : Mode n := nbr (P:=box n g) i d

theorem hop_inv (g : ℝ) (d : Fin 5) : Function.Involutive (hop (n:=n) g d) := by
  rintro ⟨r,_|_⟩ <;> simp [hop,nbr_disp]

theorem rung_inv : Function.Involutive (rung (n:=n)) := by
  intro i; simp [rung]

theorem kernel_rung (p i j : Mode n) :
    kernel p i (rung j) = -parityM p * kernel p i j := by
  rw [kernel,kernel,(ar_eigen p).1,(ai_eigen p).1]
  ring

theorem kernel_hopR (g : ℝ) (p i j : Mode n) :
    (∑ d, kernel p i (hop g d j)) = -yVal p * kernel p i j := by
  simp only [kernel,sum_add_distrib,← mul_sum,hop,(ar_eigen p).2,(ai_eigen p).2]
  ring

theorem kernel_hopL (g : ℝ) (p i j : Mode n) :
    (∑ d, kernel p (hop g d i) j) = -yVal p * kernel p i j := by
  simp only [kernel,sum_add_distrib,← sum_mul,hop,(ar_eigen p).2,(ai_eigen p).2]
  ring

theorem factor_shift (u : Wave (box n g)) (x : ℝ) (f : Mode n → Mode n → ℝ) :
    (∑ i : Mode n, ∑ j : Mode n, C u i j * (x * f i j)) / vol (box n g) =
    x * ((∑ i : Mode n, ∑ j : Mode n, C u i j * f i j) / vol (box n g)) := by
  rw [← mul_div_assoc]
  simp only [mul_sum]
  exact congrArg (· / vol (box n g)) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm ..)

theorem shifted_rung (u : Wave (box n g)) (p : Mode n) :
    shifted u id rung p = -parityM p * intensity u p := by
  rw [← shifted_id]
  simp only [shifted,id_eq,kernel_rung]
  exact factor_shift u _ (kernel p)

theorem shifted_hopR (u : Wave (box n g)) (f : Mode n → Mode n) (p : Mode n) :
    (∑ d, shifted u f (hop g d) p) = -yVal p * shifted u f id p := by
  unfold shifted
  rw [← sum_div,sum3]
  simp only [id_eq,← mul_sum,kernel_hopR]
  exact factor_shift u _ (fun i j => kernel p (f i) j)

theorem shifted_hopL (u : Wave (box n g)) (p : Mode n) :
    (∑ d, shifted u (hop g d) id p) = -yVal p * intensity u p := by
  rw [← shifted_id]
  unfold shifted
  rw [← sum_div,sum3]
  simp only [id_eq,← mul_sum,kernel_hopL]
  exact factor_shift u _ (kernel p)

theorem shifted_second (u : Wave (box n g)) (p : Mode n) :
    (∑ d, ∑ e, shifted u (hop g d) (hop g e) p) = yVal p ^ 2 * intensity u p := by
  simp only [shifted_hopR,← mul_sum,shifted_hopL]
  ring

end Bilayer.Order
