module

public import Bilayer.Twelve.Twists

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Verifying a signed orbit table

Twelve bits per configuration give a path and the index of its representative.
An out-of-range index must exhibit a stabilizer with character minus one. -/

theorem swap_lt (i j : Pin) {m : ℕ} (hm : m < 4096) : bitSwap i j m < 4096 := by
  have he : ∀ i : Pin, 2^i.val < 2^12 := by decide
  rw [bitSwap]
  split
  · exact hm
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hm (he i)) (he j)

theorem act_mem (w : Mask4) {m : ℕ} (hm : m ∈ balanced) : act w m ∈ balanced := by
  rw [mem_balanced] at hm ⊢
  refine ⟨swap_lt _ _ (swap_lt _ _ hm.1),?_⟩
  rw [bits_act,←hm.2]
  exact Equiv.sum_comp (exchange2 w) fun i => (bits m i).toNat

structure Route where
  color : Color
  size : ℕ
  table : ℕ
  reprs : ℕ

namespace Route

def index (p : Route) (m : ℕ) := (p.table >>> (12*m+4)) % 256
def via (p : Route) (m : ℕ) := (p.table >>> (12*m)) % 16
def rep (p : Route) (i : ℕ) := (p.reprs >>> (12*i)) % 4096
def neg (p : Route) (m : ℕ) := reverseSign p.color (p.via m)

def pathOK (p : Route) (m : ℕ) :=
  if p.index m < p.size then p.rep (p.index m) == travel p.color (p.via m) m
  else p.neg m && m == travel p.color (p.via m) m

def ready (p : Route) := balanced.all p.pathOK

def coeff (p : Route) (m : ℕ) : ℤ :=
  if p.index m < p.size then (if p.neg m then -1 else 1) else 0

def pull (p : Route) (v : Bits → ℝ) (i : ℕ) := v (bits (p.rep i))

variable {p : Route} {v : Bits → ℝ} {m : ℕ}

theorem pull_eq (hp : p.ready) (hv : HasColor p.color v) (hm : m ∈ balanced) :
    v (bits m) = (p.coeff m:ℝ) * p.pull v (p.index m) := by
  have h := List.all_eq_true.mp hp m hm
  have e := move_word hv (p.via m) m
  change _ = wSign (p.neg m) * v (bits m) at e
  rw [coeff,pull]
  rw [pathOK] at h
  split
  next t =>
    rw [ite_eq_left t,beq_iff_eq] at h
    rw [h,e]
    cases p.neg m <;> simp [wSign]
  next t =>
    rw [ite_eq_right t,Bool.and_eq_true,beq_iff_eq] at h
    rw [← h.2,h.1] at e
    simp [wSign] at e
    push_cast
    linarith

theorem coeff_le (p : Route) (m : ℕ) : |p.coeff m| ≤ 1 := by
  rw [coeff]; split_ifs <;> simp

end Route
end Bilayer.Block.Twelve
