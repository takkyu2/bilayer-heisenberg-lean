module

public import Bilayer.Layer.Stripe

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY.Square.Bands.Rays

variable {ι : Type} [Fintype ι]

theorem row_nonneg {F : ℝ → ℝ} (hs : ∀ p, I (flipM p) F = I p F)
    (k : ℕ) (b : Bool) (r : ι → CellIndex) (f : ι → ℝ)
    (h : ∀ s, 0 ≤ (-1:ℝ)^k * ∑ p, face s b (fun i => shiftedPoint k (r i)) f p * I p F) :
    0 ≤ (-1:ℝ)^k * rowForm k b r f (observe I F) := by
  rw [row_observe hs,← mul_div_assoc]
  refine div_nonneg ?_ (by positivity)
  have hh := add_nonneg (h false) (h true)
  rw [← mul_add,← sum_add_distrib] at hh
  refine hh.trans_eq ?_
  congr 1
  refine sum_congr rfl fun p _ => ?_
  unfold face
  cases hp : p.2 <;> simp

theorem row_even (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (k : ℕ) (b : Bool) (r : ι → CellIndex) (f : ι → ℝ)
    (hr : ∀ i, k + (r i).1 + k ≤ n) :
    0 ≤ (-1:ℝ)^k * rowForm k b r f (observe I (Pole.mono (2*k))) := by
  apply row_nonneg
  · intro p
    rw [hI,hI,Dynamic.spectrum,Dynamic.spectrum,flip_inv p,add_comm]
  intro s
  simp only [hI,two_mul]
  exact face_even hg hu s b f fun i => ⟨Nat.le_add_right _ _,hr i⟩

theorem row_ray (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hray : ∀ p t, 0 < t → I p (ray t) = resolvent u p t)
    {t : ℝ} (ht : 0 < t) (b : Bool) (r : ι → CellIndex) (f : ι → ℝ)
    (hr : ∀ i, (r i).1 ≤ n) :
    0 ≤ (-1:ℝ)^0 * rowForm 0 b r f (observe I (ray t)) := by
  apply row_nonneg
  · intro p
    rw [hray _ _ ht,hray _ _ ht,Pole.resolvent,Pole.resolvent,bothDirections,bothDirections,
      flip_inv p,add_comm]
  intro s
  simp only [hray _ _ ht,pow_zero,one_mul]
  exact face_pole hg hu s b f (fun i => by simpa [shiftedPoint] using hr i) ht

theorem row_channel (hn : 8 ≤ n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (hr : ∀ p t, 0 < t → I p (ray t) = resolvent u p t)
    (j : Slot) (b : Bool) (f : Fin 35 → ℝ) :
    0 ≤ (-1:ℝ)^level j * rowForm (level j) b (fun i : Fin 35 => atPoint i)
      f (observe I (XY.Square.Bands.channel j)) := by
  by_cases hj : j.val < 3
  · simp only [level,XY.Square.Bands.channel,ite_eq_left hj]
    exact row_even hg hu hI _ _ _ _ fun i => by simp only [atPoint]; omega
  simp only [level,XY.Square.Bands.channel,ite_eq_right hj]
  exact row_ray hg hu hr (t := frequency j)
    (by linarith only [frequency_bound (k:=j) (by omega)]) _ _ _
      fun i => by simp only [atPoint]; omega

end Bilayer.Layer
