module

public import Bilayer.Order.Walk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


open scoped Real

/-! # Uniform local integrability on the punctured even grids -/

def distance (x : Coord n) := min x.val (side n - x.val)
def half (x : Coord n) := decide (x.val ≤ side n - x.val)
def radius (k : Rung n) := max (distance k.1) (distance k.2)

theorem distance_spec (x : Coord n) :
    x = if half x then (distance x : Coord n) else -(distance x : Coord n) := by
  have hl : x.val < side n := ZMod.val_lt x
  by_cases h : x.val ≤ side n - x.val
  · simp [half,h,distance]
  simp [half,h,distance,min_eq_right (le_of_not_ge h),Nat.cast_sub hl.le,Coord]

theorem distance_eq {x y : Coord n} (he : half x = half y) (h : distance x = distance y) :
    x = y := by
  have hh := distance_spec x
  rw [h,he] at hh
  exact hh.trans (distance_spec y).symm

theorem radius_zero {k : Rung n} (h : radius k = 0) : k = 0 := by
  have he (x : Coord n) (hx : distance x = 0) : x = 0 := by
    simpa [hx] using distance_spec x
  unfold radius at h
  exact Prod.ext (he _ (by omega)) (he _ (by omega))

theorem cosC_nat (n j : ℕ) :
    cosC (n:=n) (j : Coord n) = Real.cos (2 * π * j / side n) := by
  have h := ZMod.stdAddChar_coe (N:=side n) (j:ℤ)
  rw [Int.cast_natCast,Int.cast_natCast] at h
  rw [cosC,unitC,h,← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem cosC_distance (x : Coord n) :
    cosC x ≤ 1 - 8 * ((distance x : ℝ) / side n)^2 := by
  have h : cosC x = Real.cos (2 * π * distance x / side n) := by
    conv_lhs => arg 1; rw [distance_spec x]
    split <;> simp [cosC_nat]
  have hs : 0 < (side n : ℝ) := by unfold side; positivity
  have hd : 2*(distance x:ℝ) ≤ side n := by
    exact_mod_cast (show 2*distance x ≤ side n by unfold distance; omega)
  have hθ : |2 * π * distance x / side n| ≤ π := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]
  rw [h]
  apply (Real.cos_le_one_sub_mul_cos_sq hθ).trans_eq
  field_simp
  ring

theorem edge_radius (k : Rung n) : gamma k ≤ 1 - (2*(radius k:ℝ) / side n)^2 := by
  have he := cosC_distance k.1
  have hf := cosC_distance k.2
  rw [gamma,radius,mul_div_assoc,mul_pow]
  rcases le_total (distance k.1) (distance k.2) with h|h
  · rw [max_eq_right h]
    linarith [(abs_le.mp (cosC_bound k.1)).2]
  rw [max_eq_left h]
  linarith [(abs_le.mp (cosC_bound k.2)).2]

def pole (z : ℝ) := (Real.sqrt (1-z))⁻¹

@[simp] theorem pole_one : pole 1 = 0 := by simp [pole]
theorem pole_nonneg (z : ℝ) : 0 ≤ pole z := by unfold pole; positivity
@[simp] theorem gamma_zero : gamma (0 : Rung n) = 1 := by norm_num [gamma]

theorem pole_bound (k : Rung n) : pole (gamma k) ≤ (side n:ℝ)/(2*radius k) := by
  by_cases h : radius k = 0
  · rw [h,radius_zero h]; simp
  have h₁ : 0 < (radius k : ℝ) := by positivity
  have h₂ : 0 < (side n : ℝ) := by unfold side; positivity
  have he : 2*(radius k:ℝ)/side n ≤ Real.sqrt (1-gamma k) := by
    rw [Real.le_sqrt (by positivity) (by linarith [edge_radius k,sq_nonneg (2*(radius k:ℝ)/side n)])]
    linarith [edge_radius k]
  simpa only [pole,one_div,inv_div] using one_div_le_one_div_of_le (by positivity) he

def label (k : Rung n) : (Bool × Bool × Bool) × ℕ :=
  ((half k.1, half k.2, decide (distance k.1 ≤ distance k.2)), min (distance k.1) (distance k.2))

def shell (n r : ℕ) := univ.filter (fun k : Rung n => radius k = r)

theorem shell_count (n r : ℕ) : (shell n r).card ≤ 8 * (r+1) := by
  let t : Finset ((Bool × Bool × Bool) × ℕ) := univ ×ˢ range (r+1)
  have h : (shell n r).card ≤ t.card := by
    apply card_le_card_of_injOn label
    · intro k hk
      simp only [mem_coe,t,label,mem_product,mem_univ,mem_range,true_and]
      have hr := (mem_filter.mp hk).2
      unfold radius at hr
      omega
    intro k hk l hl he
    have hr := (mem_filter.mp hk).2
    have ht := (mem_filter.mp hl).2
    unfold radius at hr ht
    simp only [label,Prod.mk.injEq,decide_eq_decide] at he
    exact Prod.ext (distance_eq he.1.1 (by omega)) (distance_eq he.1.2.1 (by omega))
  simpa [t] using h


theorem shell_bound (n r : ℕ) :
    (∑ k ∈ shell n (r+1), pole (gamma k)) ≤ 8 * (side n:ℝ) := by
  calc
    _ ≤ ∑ _k ∈ shell n (r+1), (side n:ℝ) / (2 * ((r:ℝ)+1)) := by
      apply sum_le_sum
      intro k hk
      apply (pole_bound k).trans
      rw [(mem_filter.mp hk).2,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : ((shell n (r+1)).card:ℝ) ≤ 8 * ((r:ℝ)+1+1) := by exact_mod_cast shell_count n (r+1)
      apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (side n:ℝ) / (2 * ((r:ℝ)+1)))).trans
      field_simp
      nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem disk_bound (n r : ℕ) :
    (∑ k : Rung n with radius k ≤ r, pole (gamma k)) ≤ (r:ℝ) * (8 * (side n:ℝ)) := by
  have he : (∑ k : Rung n with radius k ≤ r, pole (gamma k)) =
      ∑ i ∈ range (r+1), ∑ k ∈ shell n i, pole (gamma k) := by
    rw [← sum_fiberwise_of_maps_to (t:=range (r+1)) (g:=radius)
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2))]
    refine sum_congr rfl fun i hi => sum_congr ?_ (fun _ _ => rfl)
    rw [filter_filter]
    have hi' : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    ext k
    simp only [shell,mem_filter,mem_univ,true_and]
    omega
  rw [he,sum_range_succ',show (∑ k ∈ shell n 0, pole (gamma k)) = 0 by
    exact sum_eq_zero (fun k hk => by rw [radius_zero (mem_filter.mp hk).2,gamma_zero,pole_one]),add_zero]
  exact (sum_le_sum fun i _ => shell_bound n i).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end Bilayer.Order
