module

public import Bilayer.Pole.ReachSet

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 500000

def character (p : Mode n) (x : Addr) :=
  tau p.2 x.2 * (charC p.1 (wrap n x.1)).re

theorem kernel_place (p j : Mode n) (x : Addr) :
    kernel p (place j x) j = character p x := by
  rw [kernel_val,← basis_slide]
  have h : slide j (place j x) = (wrap n x.1,x.2) := by
    rcases j with ⟨_,_|_⟩ <;> rcases x with ⟨_,_|_⟩ <;> simp [slide,place]
  rw [h,basis,Complex.re_ofReal_mul]
  rfl

theorem odd_fourier (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (p : Mode n) :
    densityAt u p k =
      (∑ x ∈ reachSet k, character p x * Dynamic.central u k x) / vol (box n g) := by
  rw [Dynamic.fourier,sum_comm]
  have h (j : Mode n) := sum_odd hu hk hn j (fun i => kernel p i j)
  simp only [h,kernel_place,Dynamic.central]
  rw [sum_comm]
  simp only [← sum_mul]
  exact congrArg (fun z => z / vol (box n g)) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem odd_both (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (p : Mode n) :
    spectrum u p k = (∑ x ∈ reachSet k,
      (character p x + character (flipM p) x) / 2 * Dynamic.central u k x) /
      vol (box n g) := by
  rw [Dynamic.spectrum,odd_fourier hu hk hn,odd_fourier hu hk hn,← add_div,← sum_add_distrib,
    div_right_comm, sum_div]
  simp only [div_mul_eq_mul_div,add_mul,sum_div]

theorem odd_average (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (w : Mode n → ℝ) :
    ∑ p, w p * spectrum u p k =
      ∑ x ∈ reachSet k, ((∑ p : Mode n,
        w p * ((character p x + character (flipM p) x)/2)) / vol (box n g)) *
          Dynamic.central u k x := by
  simp only [odd_both hu hk hn,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  simp only [sum_div,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  ring

end Bilayer.Pole
