module

public import Bilayer.Pole.Branch
public import Bilayer.Dynamic.Inversion

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Ward RP Bilayer.Dynamic
open XY (Op ev)

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 500000

theorem data_swap (v : Wave P) (i j : Site P) (k : ℕ) :
    data v i j k = data v j i k := by
  let _ : Fintype (Config P) := Pi.instFintype
  rw [data,data,prodR_comm,prodR,prodR,pairing_adjoint,Matrix.conjTranspose_pow,
    (excitation_hermitian P v).eq]

def pulse (i : Vertex n) (j : Vertex n) : ℝ := if j = i then 1 else 0

def productData (u : Wave (box n g)) (k : ℕ) (a b : Vertex n → ℝ) :=
  ∑ i : Vertex n, ∑ j : Vertex n, data u i j k * (a i*b j)

theorem product_probe (u : Wave (box n g)) (k : ℕ) (a : Vertex n → ℝ) :
    probe u a k = 4*productData u k a a := probe_eq u a k

theorem pulse_product (u : Wave (box n g)) (k : ℕ) (i j : Vertex n) :
    productData u k (pulse i) (pulse j) = data u i j k := by
  simp only [productData,pulse,mul_ite,mul_zero,mul_one,
    sum_ite_eq',mem_univ,↓reduceIte]

theorem readout_cross (hu : mass u = 1) (k : ℕ) (a b : Vertex n → ℝ) :
    (ev (changeBasis g u) (field b * ((shifted u)^k * field a))).re =
      2*(productData u k a b + productData u k b a) := by
  have h := polarize (changeBasis g u) ((shifted_hermitian u).pow k) a b
  rw [readout_probe hu,readout_probe hu,product_probe,product_probe] at h
  apply (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0))
  rw [← h]
  simp only [productData,Pi.add_apply,Pi.sub_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem pulse_readout (hu : mass u = 1) (k : ℕ) (i j : Vertex n) :
    (ev (changeBasis g u) (field (pulse i) * ((shifted u)^k * field (pulse j)))).re =
      4*data u i j k := by
  rw [readout_cross hu,pulse_product,pulse_product,data_swap u j i]
  ring

end Bilayer.Pole
