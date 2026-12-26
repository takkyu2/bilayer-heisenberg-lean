module

public import Bilayer.Interior.Ceiling

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Corner Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

def extra (u : ℝ) := Real.sqrt 3 * u / 96

def available (u : ℝ) (d : ℕ) :=
  (if d = 3 then 1 else max (3-(d:ℝ)) 0) * (8*extra u)

def received (u : ℝ) (d : ℕ) :=
  ((d:ℝ)-1)*extra u

def correction (u : ℝ) (d : ℕ) :=
  if d = 3 then u/4 else 0

def adjust (u : ℝ) (d : ℕ) := available u d - received u d

def incoming (u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i : Rung n) :=
  ∑ j ∈ links i ∩ M, received u (degree M j) * total (tracePair i j Y)

def outgoing (u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i : Rung n) :=
  received u (degree M i) * ∑ j ∈ links i ∩ M, total (tracePair i j Y)

theorem single (hz : 0 < z) (hu : 0 ≤ u)
    (hy : Lies M Y) (hi : i ∈ M) (hj : j ∈ links i ∩ M) (hk : k ∈ Corner.inside M i j) :
    total (routeI z u i M Y j k + routeO z u i M Y (i-j+k) k) +
        8*extra u * total (tracePair i j Y) ≤
      payI u i M Y j k + payO u M Y (i-j+k) k +
        (if k ∈ M then extra u * total (tracePair i j Y) else 0) := by
  have hij := link_ne (mem_inter.mp hj).1
  obtain ⟨hf,hfk,_⟩ := side_info (mem_inter.mp hj).1 hk
  unfold routeI routeO payI payO extra
  by_cases h : k ∈ M
  · simp only [h,not_true_eq_false,ite_false,ite_true,add_zero,zero_add,total_zero]
    have h' := mul_le_mul_of_nonneg_left (trace_budget hij hy) hu
    linarith only [h']
  simp only [ite_eq_left h,ite_eq_right h,add_zero]
  have hh := across hz hu hy hi (mem_inter.mp hj).2 hf h hij hfk
  have hn := total_nonneg (tracePair i j Y)
  have he : 0 ≤ Real.sqrt 3 * u * total (tracePair i j Y) := by positivity
  linarith only [hh,he]

theorem transfer (u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) :
    (∑ i ∈ M, incoming u M Y i) = ∑ i ∈ M, outgoing u M Y i := by
  have hi (i : Rung n) (a : Rung n → ℝ) :
      ∑ j ∈ links i ∩ M, a j = ∑ j ∈ M, if j ∈ links i then a j else 0 := by
    rw [← sum_filter,inter_comm,show M.filter (· ∈ links i) = M ∩ links i by ext; simp]
  simp only [incoming,outgoing,mul_sum,hi]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [trace_swap]
  have h : i ∈ links j ↔ j ∈ links i := ⟨link_symm,link_symm⟩
  simp only [h,mul_ite,mul_zero]

end Bilayer.Triplet.Cluster.Interior.Side
