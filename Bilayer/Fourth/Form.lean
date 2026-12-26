module

public import Bilayer.Fourth.Turn

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A function of the six endpoints of the three factors

In the fourth on-site moment both triples of sites contain the root.
Repeated endpoints of a single factor stand for three times the identity.
-/

variable {ι : Type} [DecidableEq ι]

def shares (x a b c : ι) : Prop := x = a ∨ x = b ∨ x = c

def joined (s : ι → ι → ℝ) (r : ι → ι → ι → ι → ℝ) (a b c d e f : ι) :=
  if a=b then 3*r c d e f
  else if c=d then 3*r a b e f
  else if e=f then 3*r a b c d
  else if a=c then path s r a b d e f
  else if b=c then path s r b a d e f
  else if a=d then path s r a b c e f
  else if b=d then path s r b a c e f
  else if c=e then path s r c f d a b
  else if d=e then path s r d f c a b
  else if c=f then path s r c e d a b
  else if d=f then path s r d e c a b
  else if a=e then path s r a b f c d
  else if b=e then path s r b a f c d
  else if a=f then path s r a b e c d
  else path s r b a e c d

variable {a b c d e f : Site P} {u : Wave P}


set_option maxHeartbeats 800000 in
theorem joined_eq {x : Site P} (h₁ : shares x a b c) (h₂ : shares x d e f) (u : Wave P) :
    triple u a b c d e f = joined (oneD u) (twoD u) a b c d e f := by
  unfold joined
  by_cases hab : a=b
  · subst b
    simp only [ite_true,triple,scalar_eq,LinearMap.add_apply,one_apply_eq_self,add_left,
      twoD,scalar_adj]
    ring
  rw [ite_eq_right hab]
  by_cases hcd : c=d
  · subst d
    simp only [ite_true,triple,scalar_eq,LinearMap.add_apply,one_apply_eq_self,add_right,twoD]
    ring
  rw [ite_eq_right hcd]
  by_cases hef : e=f
  · subst f
    simp only [ite_true,triple,scalar_eq,LinearMap.add_apply,one_apply_eq_self,map_add,add_right,twoD]
    ring
  rw [ite_eq_right hef]
  by_cases hac : a=c
  · rw [ite_eq_left hac]; subst c; exact path_eq hab hcd hef u
  rw [ite_eq_right hac]
  by_cases hbc : b=c
  · rw [ite_eq_left hbc,first]; subst c; exact path_eq (Ne.symm hab) hcd hef u
  rw [ite_eq_right hbc]
  by_cases had : a=d
  · rw [ite_eq_left had,middle]; subst d; exact path_eq hab (Ne.symm hcd) hef u
  rw [ite_eq_right had]
  by_cases hbd : b=d
  · rw [ite_eq_left hbd,middle,first]; subst d; exact path_eq (Ne.symm hab) (Ne.symm hcd) hef u
  rw [ite_eq_right hbd]
  by_cases hce : c=e
  · rw [ite_eq_left hce,reverse]; subst e; exact path_eq hef hcd hab u
  rw [ite_eq_right hce]
  by_cases hde : d=e
  · rw [ite_eq_left hde,reverse,middle]; subst e; exact path_eq hef (Ne.symm hcd) hab u
  rw [ite_eq_right hde]
  by_cases hcf : c=f
  · rw [ite_eq_left hcf,reverse,first]; subst f; exact path_eq (Ne.symm hef) hcd hab u
  rw [ite_eq_right hcf]
  by_cases hdf : d=f
  · rw [ite_eq_left hdf,reverse,first,middle]; subst f; exact path_eq (Ne.symm hef) (Ne.symm hcd) hab u
  rw [ite_eq_right hdf,commute_last hcd (Ne.symm hce) (Ne.symm hcf) (Ne.symm hde) (Ne.symm hdf)]
  by_cases hae : a=e
  · rw [ite_eq_left hae]; subst e; exact path_eq hab hef hcd u
  rw [ite_eq_right hae]
  by_cases hbe : b=e
  · rw [ite_eq_left hbe,first]; subst e; exact path_eq (Ne.symm hab) hef hcd u
  rw [ite_eq_right hbe]
  by_cases haf : a=f
  · rw [ite_eq_left haf,middle]; subst f; exact path_eq hab (Ne.symm hef) hcd u
  have hbf : b=f := by unfold shares at h₁ h₂; grind
  rw [ite_eq_right haf,middle,first]; subst f
  exact path_eq (Ne.symm hab) (Ne.symm hef) hcd u

end Bilayer.Dynamic.Fourth
