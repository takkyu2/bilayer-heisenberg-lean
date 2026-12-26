module

public import Bilayer.Walls
public import XXZ.PoleFull

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP
open XY XY.Square XY.Square.Mirror XY.Square.Poles XY.Square.Instrument

variable {n : ℕ}

/-! Use the same cuts as in the bilayer infrared bound.  The reflected
half is stored in the particle-reversed basis used by the pole lemma. -/

abbrev Vertex (n : ℕ) := Rung n × Bool
abbrev Bond (n : ℕ) := Rung n × Fin 5

def divide (M : Wall n) : Cut (Vertex n) (kept M) where
  l := ⟨Subtype.val,Subtype.val_injective⟩
  r := ⟨fun i => flipSite M i, (flip_involutive M).injective.comp Subtype.val_injective⟩
  dis := by
    intro i j h
    have hh := congrArg (bank M) (show i.val = flipSite M j from h)
    simp [bank_flip,i.property,j.property] at hh
  all := by
    intro x
    by_cases h : bank M x = true
    · exact ⟨⟨x,h⟩,Or.inl rfl⟩
    exact ⟨⟨flipSite M x,by simp [bank_flip,h]⟩,Or.inr ((flip_involutive M) x).symm⟩

def joint (i j : Vertex n) := piece (1/2) 1 (2*1) i j

theorem joint_symm (i j : Vertex n) : joint i j = joint j i :=
  Momentum.piece_swap _ _ _ _

def firstSite (e : Bond n) : Vertex n := (e.1,false)
def lastSite (e : Bond n) : Vertex n := (e.1-displacement n e.2,true)
def amount (g : ℝ) (e : Bond n) := (box n g).w e.2
def term (e : Bond n) := joint (firstSite e) (lastSite e)
def operator (n : ℕ) (g : ℝ) : Op (Vertex n) :=
  ∑ e : Bond n, (amount g e : ℂ) • term e

theorem amount_flip (M : Wall n) (g : ℝ) (e : Bond n) :
    amount g (flipLink M e) = amount g e :=
  (mirror M g).invariant e

theorem term_flip (M : Wall n) (e : Bond n) :
    term (flipLink M e) = joint (flipSite M (firstSite e)) (flipSite M (lastSite e)) := by
  rcases e with ⟨r,d⟩
  rw [term,joint_symm]
  simp [firstSite,lastSite,flipLink,flipSite,translate_flip]

theorem across (M : Wall n) (e : Bond n)
    (h : bank M (firstSite e) ≠ bank M (lastSite e)) :
    flipSite M (firstSite e) = lastSite e := by
  rcases e with ⟨r,d⟩
  have he : flipPoint M (r-displacement n d) = r := congrArg Prod.fst (flip_fixed M r d h)
  have hm := congrArg (flipPoint M) he
  rw [flipPoint_flipPoint] at hm
  exact Prod.ext hm.symm rfl

theorem on_one_side (M : Wall n) {i j : Vertex n} (hne : i ≠ j)
    (hi : bank M i = true) (hj : bank M j = true) :
    Good (divide M) (joint i j + joint (flipSite M i) (flipSite M j)) :=
  Good.twins (Poles.inside (divide M) (i:=⟨i,hi⟩) (j:=⟨j,hj⟩)
    (fun e => hne (congrArg Subtype.val e)) (1/2) 1)

theorem straddling (M : Wall n) (i : Vertex n) :
    Good (divide M) (joint i (flipSite M i)) := by
  by_cases hi : bank M i = true
  · exact spanning (divide M) ⟨i,hi⟩ (by norm_num) (by norm_num)
  rw [joint_symm]
  have he : bank M (flipSite M i) = true := by simp [bank_flip,hi]
  have h : Good (divide M) (joint (flipSite M i) (flipSite M (flipSite M i))) :=
    spanning (divide M) ⟨_,he⟩ (by norm_num) (by norm_num)
  rwa [flip_involutive M i] at h

theorem two_terms (M : Wall n) (e : Bond n) :
    Good (divide M) (term e + term (flipLink M e)) := by
  by_cases he : bank M (firstSite e) = bank M (lastSite e)
  · rw [term_flip,term]
    have hn : firstSite e ≠ lastSite e := by simp [firstSite,lastSite]
    by_cases h : bank M (firstSite e) = true
    · exact on_one_side M hn h (he.symm.trans h)
    have h₁ : bank M (flipSite M (firstSite e)) = true := by simp [bank_flip,h]
    have h₂ : bank M (flipSite M (lastSite e)) = true := by simp [bank_flip,← he,h]
    have hh := on_one_side M (fun eq => hn ((flip_involutive M).injective eq)) h₁ h₂
    rw [flip_involutive M _,flip_involutive M _,add_comm] at hh
    exact hh
  have hf : flipLink M e = e := flip_fixed M e.1 e.2 he
  rw [hf,term,← across M e he]
  exact (straddling _ _).add (straddling _ _)

theorem good (M : Wall n) (g : ℝ) : Good (divide M) (operator n g) := by
  let F (e : Bond n) := (amount g e : ℂ) • term e
  have he (e : Bond n) : Good (divide M) (F e + F (swapLinks M e)) := by
    change Good _ (_ + (amount g (flipLink M e) : ℂ) • term (flipLink M e))
    rw [amount_flip,← smul_add]
    exact (two_terms M e).scale ((box n g).nn e.2)
  have hh := Good.sum univ _ he
  rw [sum_add_distrib,Equiv.sum_comp (swapLinks M) F] at hh
  have hs := hh.scale (show (0:ℝ) ≤ 1/2 by norm_num)
  change Good _ (((1/2:ℝ):ℂ) • (operator n g + operator n g)) at hs
  rw [← two_smul ℂ,smul_smul] at hs
  norm_num at hs
  exact hs

end Bilayer.Pole
