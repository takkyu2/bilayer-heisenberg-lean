module

public import Bilayer.Remesh.Atoms

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

def baseMoment (k : ℕ) : ℝ :=
  if k=1 then 6/100 else if k=3 then 36/100 else if k=5 then 276/100 else 0

def anchor : Moments := fun k z => if z=0 then baseMoment k else 0

def interpolated (d : ℝ) (M : Moments) : Moments :=
  fun k z => (1-d)*M k z + d * anchor k z

theorem origin (k : ℕ) : (0 : XY.Cell) ∈ disc k := by
  rw [mem_disc]
  simp [XY.Square.SwapTail.count]

theorem expand_anchor (k : ℕ) (x y : ℝ) : expand anchor k x y = baseMoment k := by
  simp [expand,anchor,origin,basis,harm]

theorem expand_interp (k : ℕ) (x y d : ℝ) (M : Moments) :
    expand (interpolated d M) k x y = (1-d)*expand M k x y + d*baseMoment k := by
  rw [← expand_anchor k x y]
  simp only [expand,interpolated,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem eligible_anchor : Eligible anchor := by
  intro z i j
  have h : (0:ℝ) ≤ cost i * cost j := by unfold cost; positivity
  rw [anchor]
  split
  · unfold baseMoment
    split
    · have hi : i ≤ 1 := by omega
      have hj : j ≤ 1 := by omega
      interval_cases i <;> interval_cases j <;> norm_num [cost,Nat.factorial] at *
    · have hb (h₂ : 2 ≤ i+j) : 3 ≤ cost i * cost j := by
        have hp : (8:ℝ)^2 ≤ 8^(i+j) := pow_le_pow_right₀ (by norm_num) h₂
        rw [pow_add] at hp
        have hf : 1 ≤ (i.factorial:ℝ) * j.factorial := by
          exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        unfold cost
        linarith only [hp,mul_le_mul_of_nonneg_left hf
          (by positivity : (0:ℝ) ≤ 8^i * 8^j)]
      split
      · exact le_trans (by norm_num) (hb (by omega))
      split
      · exact le_trans (by norm_num) (hb (by omega))
      simpa only [abs_zero] using h
  simpa only [abs_zero] using h

theorem eligible_interp (hd : 0 ≤ d) (hd' : d ≤ 1) (hM : Eligible M) :
    Eligible (interpolated d M) := by
  intro z i j
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd'),abs_of_nonneg hd]
  linarith only [mul_le_mul_of_nonneg_left (hM z i j) (sub_nonneg.mpr hd'),
    mul_le_mul_of_nonneg_left (eligible_anchor z i j) hd]

end Bilayer.Remesh
