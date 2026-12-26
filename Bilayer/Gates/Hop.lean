module

public import Bilayer.Gates.Tickets
public import Bilayer.Weighted.HopPrice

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

def skip (α : Cell → R) (i j : R) (l : List Ticket) :=
  ∀ a ∈ l, ∀ k ∈ a.1, α (pt k) ≠ i ∧ α (pt k) ≠ j

def source (i j : R) (x : Poly R) := Filled i x ∧ Clear j x ∧ Isotropic x

def hopBill (a b : ℕ) := 817 * productFee a b / 500 + 1

variable {i j k : R} {l r : List Ticket}

theorem stays (hi : k ≠ i) (hj : k ≠ j) (hx : Filled k x) :
    Filled k (shift i j x) := by
  have h := pull_hit (Equiv.swap i j) k x
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,show hit k x = x from hx] at h
  exact h.symm

theorem no_hop (h : skip α i j l) {a b : Ticket} (ha : a ∈ l)
    (hx : Covered α a x) (hy : Covered α b y) (hc : clash a b) :
    x * shift i j y + y * shift i j x = 0 := by
  obtain ⟨k,hk,_,hx',hy'⟩ := overlap hx hy hc
  obtain ⟨hi,hj⟩ := h a ha k hk
  rw [hx'.mul_zero (stays hi hj hy'),hy'.mul_zero (stays hi hj hx'),add_zero]

theorem hop {α : Cell → Rung n} {i j : Rung n} {x y : BellVec n} (hz : 0 < z)
    (h : i ≠ j) (hd : skip α i j l)
    (hx : Rates α (source i j) l x) (hy : Rates α (source i j) r y) :
    total (x * shift i j y + y * shift i j x) ≤ cash (price hopBill l r) := by
  refine pair (f:=fun a b => a * shift i j b + b * shift i j a) hx hy
    (by simp) (by simp) ?_ ?_ (fun a b c _ _ => no_hop hd a b c) ?_
  · intro a b c; rw [map_add,add_mul,mul_add]; abel
  · intro a b c; rw [map_add,add_mul,mul_add]; abel
  intro d e u v hu hv h₁ h₂
  have hs := (mul_le_mul h₁ h₂ (total_nonneg _) (cash_nonneg _)).trans (cash_product ..)
  refine (two_hop hz h hu hv).trans
    ((mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 817/500)).trans ?_)
  simpa [hopBill] using cash_ratio (productFee d e) 817 500 (by norm_num)

theorem hop_self {α : Cell → Rung n} {i j : Rung n} {x : BellVec n} (hz : 0 < z)
    (h : i ≠ j) (hd : skip α i j l) (hx : Rates α (source i j) l x) :
    total (x * shift i j x) ≤ cash ((price hopBill l l+1)/2) := by
  have he := hop hz h hd hx hx
  rw [← two_smul ℂ,total_smul,Complex.norm_ofNat] at he
  have hr := cash_mono (show price hopBill l l ≤ (price hopBill l l+1)/2 + (price hopBill l l+1)/2 by omega)
  rw [cash_add] at hr
  linarith

end Bilayer.Triplet.Cluster.Diagram.Gates
