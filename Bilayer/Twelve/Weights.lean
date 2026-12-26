module

public import Bilayer.Twelve.Bank

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reuse a verified table of exchanges for any integer coefficients -/

def mix (W : List Mask4) (c : List ℤ) : Hamilton := c.zip W

def verifyImages (p : Route) : List Mask4 → List ℕ → Bool
  | [], [] => true
  | w::W, x::X => checkImage p w x && verifyImages p W X
  | _, _ => false

def weightedImage (r : ℕ) : List ℕ → List ℤ → ℤ
  | x::X,a::c => a * widenImage r x + weightedImage r X c
  | _,_ => 0

theorem image_rule {p : Route} {W : List Mask4} {X : List ℕ} (h : verifyImages p W X)
    (c : List ℤ) : pack (p.block (mix W c)) = weightedImage p.size X c := by
  rw [Route.pack_block]
  induction W generalizing X c with
  | nil =>
    cases X with
    | nil => cases c <;> simp [mix,weightedImage]
    | cons => simp [verifyImages] at h
  | cons w W ih =>
    cases X with
    | nil => simp [verifyImages] at h
    | cons x X =>
      rw [verifyImages,Bool.and_eq_true,checkImage,beq_iff_eq] at h
      cases c with
      | nil => simp [mix,weightedImage]
      | cons a c =>
        change (List.map _ ((a,w)::mix W c)).sum = _
        rw [List.map_cons,List.sum_cons,weightedImage,ih h.2,h.1]

end Bilayer.Block.Twelve
