module

public import Bilayer.Fourth.Comm

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The symmetric expectation on a star of three bonds -/

variable {a b c d e f : Site P} {u : Wave P}

def triple (u : Wave P) (a b c d e f : Site P) :=
  prodR (scalar a b u) (scalar c d (scalar e f u))

theorem reverse (u : Wave P) (a b c d e f : Site P) :
    triple u a b c d e f = triple u e f c d a b := by
  rw [triple,triple,← scalar_adj,prodR_comm]

theorem first (u : Wave P) (a b c d e f : Site P) :
    triple u a b c d e f = triple u b a c d e f := by
  rw [triple,scalar_comm a b,triple]

theorem middle (u : Wave P) (a b c d e f : Site P) :
    triple u a b c d e f = triple u a b d c e f := by
  rw [triple,scalar_comm c d,triple]

theorem last (u : Wave P) (a b c d e f : Site P) :
    triple u a b c d e f = triple u a b c d f e := by
  rw [triple,scalar_comm e f,triple]

variable {ι : Type} [DecidableEq ι]

def anticom (s : ι → ι → ℝ) (r : ι → ι → ι → ι → ℝ) (a b c e f : ι) :=
  if b=c then 3*s e f - 2*r a b e f else r b c e f

theorem symmetric (h : a ≠ b) (i : a ≠ c) (u : Wave P) (e f : Site P) :
    triple u a b a c e f + triple u a c a b e f = 2*anticom (oneD u) (twoD u) a b c e f := by
  rw [triple,triple,scalar_adj a b,scalar_adj a c u]
  by_cases j : b = c
  · subst c
    rw [anticom,ite_eq_left rfl,scalar_square h,oneD,avg,twoD,scalar_adj a b]
    simp only [sub_right,add_right]; ring
  rw [anticom,ite_eq_right j,← add_right,scalar_triangle h i j,twoD,scalar_adj]
  simp only [add_right,two_mul]

def star (s : ι → ι → ℝ) (r : ι → ι → ι → ι → ℝ) (a b c d : ι) :=
  anticom s r a b c a d + anticom s r a c d a b - anticom s r a b d a c

theorem star_eq (h : a ≠ b) (i : a ≠ c) (j : a ≠ d) (u : Wave P) :
    triple u a b a c a d = star (oneD u) (twoD u) a b c d := by
  have h₀ := symmetric h i u a d
  have h₁ := symmetric i j u a b
  have h₂ := symmetric h j u a c
  rw [reverse u a d a c,reverse u a c a d] at h₁
  rw [reverse u a d a b] at h₂
  unfold star
  linarith only [h₀,h₁,h₂]

end Bilayer.Dynamic.Fourth
