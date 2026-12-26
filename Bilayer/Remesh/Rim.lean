module

public import Bilayer.Remesh.Cells

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

variable {C : Chart} {F : Grid}

def edge := (360000060:ℝ)

theorem far (hm : 1/2 ≤ (m:ℝ)/n) (a : Bool) (i : ℕ) (hi : m ≤ i) :
    1/2 ≤ point n a i := by
  have h : m ≤ XY.Square.Bands.node a i := by unfold XY.Square.Bands.node; split <;> omega
  exact hm.trans (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))

theorem away (hC : Reachable C) (hF : OnGrid n (screen (program C)) M 1 F)
    (hm : 1/2 ≤ (m:ℝ)/n) (a b : Bool) (i j : ℕ) (hi : i < n) (hj : j < n)
    (h : m ≤ i ∨ m ≤ j) : F a b i j ≤ edge := by
  obtain ⟨w,hw,he⟩ := hF a b i j hi hj
  have ht : 1/2 ≤ max (point n a i) (point n b j) := by
    rcases h with h|h
    · exact le_max_of_le_left (far hm _ _ h)
    exact le_max_of_le_right (far hm _ _ h)
  rw [he]
  refine (hw.simple (hC _ _)).trans ?_
  unfold edge
  linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 30)
    (by norm_num : (0:ℝ) < 1/2) ht]

theorem tail_sum (f : ℕ → ℝ) (hm : m ≤ n) (x : ℝ)
    (h : ∀ i, m ≤ i → i < n → f i ≤ x) :
    ∑ i ∈ range n, f i ≤ (∑ i ∈ range m, f i) + ((n:ℝ)-m)*x := by
  have hh : ∑ i ∈ range (n-m), f (m+i) ≤ ∑ _ ∈ range (n-m), x :=
    sum_le_sum fun i hi => h _ (by omega) (by have := mem_range.mp hi; omega)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hm] at hh
  conv_lhs => rw [← Nat.add_sub_of_le hm,sum_range_add]
  exact add_le_add le_rfl hh

theorem exterior (hC : Reachable C) (hF : OnGrid n (screen (program C)) M 1 F)
    (hmn : m ≤ n) (hm : 1/2 ≤ (m:ℝ)/n) :
    area n F ≤ area m F + 4*((n:ℝ)^2-m^2)*edge := by
  have h (a b : Bool) :
      ∑ i ∈ range n, ∑ j ∈ range n, F a b i j ≤
      (∑ i ∈ range m, ∑ j ∈ range m, F a b i j) + ((n:ℝ)^2-m^2)*edge := by
    have h₁ (i : ℕ) (hmi : m ≤ i) (hi : i < n) :
        ∑ j ∈ range n, F a b i j ≤ (n:ℝ)*edge := by
      simpa only [sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=range n) fun j hj => away hC hF hm a b i j hi (mem_range.mp hj) (.inl hmi))
    have h₂ (i : ℕ) (hi : i ∈ range m) :=
      tail_sum (F a b i) hmn edge fun j hj hj' =>
        away hC hF hm a b i j ((mem_range.mp hi).trans_le hmn) hj' (.inr hj)
    have h₃ := sum_le_sum h₂
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h₃
    linarith only [h₃,tail_sum _ hmn _ h₁]
  simp only [area,Fintype.sum_bool]
  linarith only [h true true,h true false,h false true,h false false]

end Bilayer.Remesh
