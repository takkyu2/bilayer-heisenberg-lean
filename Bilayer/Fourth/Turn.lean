module

public import Bilayer.Fourth.Triple

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Changing the common endpoint of two successive factors -/

variable {a b c d e f : Site P} {u : Wave P}

theorem rotate (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (u : Wave P) (e f : Site P) :
    triple u a b a c e f = triple u b c b a e f + twoD u b c e f - twoD u c a e f := by
  have H := congrArg (fun A : Op P => prodR u (A (scalar e f u))) (comm_turn h i j)
  simp only [comm,LinearMap.sub_apply,sub_right,mul_apply_eq_comp] at H
  have R : triple u a b a c e f - triple u a c a b e f =
      triple u b c b a e f - triple u b a b c e f := by
    simp only [triple,scalar_adj,scalar_comm b a]
    exact H
  have u₁ := symmetric h i u e f
  have u₂ := symmetric j h.symm u e f
  rw [anticom,ite_eq_right j] at u₁
  rw [anticom,ite_eq_right i.symm] at u₂
  linarith only [R,u₁,u₂]

theorem commute_last (h : c ≠ d) (he : e ≠ c) (hf : f ≠ c) (he' : e ≠ d)
    (hf' : f ≠ d) (u : Wave P) (a b : Site P) :
    triple u a b c d e f = triple u a b e f c d := by
  rw [triple,triple,← mul_apply_eq_comp,(commute_apart h he he' hf hf').eq,mul_apply_eq_comp]

theorem separated (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (hea : e ≠ a) (hfa : f ≠ a)
    (heb : e ≠ b) (hfb : f ≠ b) (hec : e ≠ c) (hfc : f ≠ c) (u : Wave P) :
    triple u a b a c e f = twoD u b c e f := by
  have m : triple u a b a c e f = triple u a c a b e f := by
    rw [commute_last i hea hfa hec hfc,reverse,← commute_last h hea hfa heb hfb]
  have hh := symmetric h i u e f
  rw [anticom,ite_eq_right j] at hh
  linarith only [m,hh]

variable {ι : Type} [DecidableEq ι]

def path (s : ι → ι → ℝ) (r : ι → ι → ι → ι → ℝ) (a b c e f : ι) :=
  if b = c then 3*s e f - 2*r a b e f
  else if e=a then star s r a b c f
  else if f=a then star s r a b c e
  else if e=b then star s r b c a f + r b c e f - r c a e f
  else if f=b then star s r b c a e + r b c e f - r c a e f
  else if e=c then star s r c a b f + r b c e f - r a b e f
  else if f=c then star s r c a b e + r b c e f - r a b e f
  else r b c e f

theorem path_eq (h : a ≠ b) (i : a ≠ c) (l : e ≠ f) (u : Wave P) :
    triple u a b a c e f = path (oneD u) (twoD u) a b c e f := by
  unfold path
  split
  next h' =>
    subst c
    have r := symmetric h h u e f
    rw [anticom,ite_eq_left rfl] at r
    linarith only [r]
  next j =>
    split
    next h' => subst e; exact star_eq h i l u
    next hea =>
      split
      next h' => subst f; rw [last]; exact star_eq h i l.symm u
      next hfa =>
        split
        next h' => subst e; rw [rotate h i j,star_eq j h.symm l]
        next heb =>
          split
          next h' => subst f; rw [rotate h i j,last,star_eq j h.symm l.symm]
          next hfb =>
            split
            next h' =>
              subst e
              rw [rotate h i j,rotate j h.symm i.symm,star_eq i.symm (Ne.symm j) l]
              ring
            next hec =>
              split
              next h' =>
                subst f
                rw [rotate h i j,rotate j h.symm i.symm,last,star_eq i.symm (Ne.symm j) l.symm]
                ring
              next hfc => exact separated h i j hea hfa heb hfb hec hfc u

end Bilayer.Dynamic.Fourth
