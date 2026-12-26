module

public import Bilayer.Gates.Hop
public import Bilayer.Weighted.Matched

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

def contractBill (s : Units) (a b : ℕ) := s.Q * productFee a b / s.P + 1
def scatterBill (a b : ℕ) := 289 * productFee a b / 250 + 1

variable {α₀ : Cell → Rung n} {x₀ y₀ : BellVec n} {l r : List Ticket}

theorem bond (hr : Domain s z t) (hx : source 0 (ex n) x₀) (hy : source (ex n) 0 y₀)
    {d e : ℕ} (ha : total x₀ ≤ cash d) (hb : total y₀ ≤ cash e) :
    total (trace z 0 (ex n) (x₀*y₀)) ≤ cash (contractBill s d e) ∧
    total (shift 0 (ex n) (x₀*y₀) - cord z 0 (ex n) * trace z 0 (ex n) (x₀*y₀)) ≤
      cash (scatterBill d e) := by
  let T := x₀*y₀
  have h : Filled 0 T := hx.1.mul _
  have h' : Filled (ex n) T := hy.1.mul_right _
  have hd : trace z 0 (ex n) T = (-2:ℂ) • away 0 (pairOp z 0 (ex n) T) := by
    rw [trace,LinearMap.smul_apply,pair_return hr.pos (east_ne n) h h',smul_smul]
    congr 1; ring
  have hu := match_prod hr.pos (east_ne n) hx.1 hx.2.1 hx.2.2 hy.2.1 hy.1
  have hc := (mul_le_mul ha hb (total_nonneg _) (cash_nonneg _)).trans (cash_product ..)
  constructor
  · rw [hd,total_smul,norm_neg,Complex.norm_ofNat]
    refine le_trans ?_ (cash_ratio _ _ _ hr.p)
    have hw : (s.Q:ℝ)/s.P = 2 * (1/(6*q z)) := by
      rw [show (s.Q:ℝ)/s.P = s.share⁻¹ from (inv_div ..).symm,← hr.val]
      have := q_pos hr.pos
      field_simp
      ring
    rw [hw,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hu.1.trans ?_) (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by have := q_pos hr.pos; positivity)
  have hs : shift 0 (ex n) T - cord z 0 (ex n) * trace z 0 (ex n) T =
      (2:ℂ) • hit 0 (pairOp z 0 (ex n) T) := by
    have he := double_exchange hr.pos (east_ne n) h h'
    rw [neg_smul] at hd
    have hh := congrArg (fun w => (2:ℂ) • w) (split_hit 0 (pairOp z 0 (ex n) T))
    simp only [smul_add] at hh
    rw [← hh] at he
    linear_combination (norm := abel) -he + hd
  rw [hs,total_smul,Complex.norm_ofNat]
  refine le_trans ?_ (cash_ratio (productFee d e) 289 250 (by norm_num))
  push_cast
  have hm := hu.2
  rw [mul_assoc] at hm
  unfold T
  linarith only [hm,hc]

theorem contract_le (hr : Domain s z t) (hx : Rates α₀ (source 0 (ex n)) l x₀)
    (hy : Rates α₀ (source (ex n) 0) r y₀) :
    total (trace z 0 (ex n) (x₀*y₀)) ≤ cash (price (contractBill s) l r) := by
  refine pair (f:=fun x y => trace z 0 (ex n) (x*y)) hx hy
    (by simp) (by simp) (by simp [add_mul]) (by simp [mul_add]) ?_
    (fun h k ha hb => (bond hr h k ha hb).1)
  intro a b u v _ ha hb _ _ h
  rw [overlap_mul ha hb h,map_zero]

theorem scatter_le (hr : Domain s z t) (hx : Rates α₀ (source 0 (ex n)) l x₀)
    (hy : Rates α₀ (source (ex n) 0) r y₀) :
    total (shift 0 (ex n) (x₀*y₀) - cord z 0 (ex n) * trace z 0 (ex n) (x₀*y₀)) ≤
      cash (price scatterBill l r) := by
  refine pair (f:=fun x y => shift 0 (ex n) (x*y) - cord z 0 (ex n) * trace z 0 (ex n) (x*y))
    hx hy (by simp) (by simp) ?_ ?_ ?_ (fun h k ha hb => (bond hr h k ha hb).2)
  · intro a b c; simp only [add_mul,map_add,mul_add]; abel
  · intro a b c; simp only [mul_add,map_add]; abel
  intro a b u v _ ha hb _ _ h
  simp [overlap_mul ha hb h]

end Bilayer.Triplet.Cluster.Diagram.Gates
