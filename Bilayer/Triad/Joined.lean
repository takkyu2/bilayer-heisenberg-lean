module

public import Bilayer.Triad.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open Lin

variable {u : Wave (box n g)} {i j a b c d : Addr}

/-- The first address carries the free spin. The other two are a scalar bond.
The origin is shared by all triples in a block. -/
def Good (i a b : Addr) : Prop :=
  Near i ∧ Near a ∧ Near b ∧ i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
    (i = home ∨ a = home ∨ b = home)

def joined (i a b j c d : Addr) : Lin :=
  if i=j then mul 3 (f a b c d)
  else if j=a then firstEnd j b i c d
  else if j=b then firstEnd j a i c d
  else if i=c then firstEnd i d j a b
  else if i=d then firstEnd i c j a b
  else if a=c then contracted i j a b d
  else if a=d then contracted i j a b c
  else if b=c then contracted i j b a d
  else contracted i j b a c

theorem joined_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : Good i a b) (hb : Good j c d) :
    val u (joined i a b j c d) = form (spin u i a b) (spin u j c d) := by
  obtain ⟨hi,ha,hb',hia,hib,hab,o₁⟩ := ha
  obtain ⟨hj,hc,hd,hjc,hjd,hcd,o₂⟩ := hb
  rw [joined]
  split
  next h =>
    subst j
    rw [val_mul,val_f hn hu.1,same_first (u:=u)]
    norm_num
  rename_i hij
  split
  next h =>
    subst a
    rw [exchange_eq]
    exact firstEnd_val hn hg hu hj hb' hi hc hd hab hcd
  rename_i hja
  split
  next h =>
    subst b
    rw [exchange_eq,spin_commute u j a j]
    exact firstEnd_val hn hg hu hj ha hi hc hd hab.symm hcd
  rename_i hjb
  split
  next h =>
    subst c
    rw [swap,exchange_eq]
    exact firstEnd_val hn hg hu hi hd hj ha hb' hcd hab
  rename_i hic
  split
  next h =>
    subst d
    rw [swap,exchange_eq,spin_commute u i c i]
    exact firstEnd_val hn hg hu hi hc hj ha hb' hcd.symm hab
  rename_i hid
  split
  next h =>
    subst c
    exact contracted_val hn hg hu hi hj ha hb' hd hia hib hid hja hjb hjd hab hcd
  rename_i hac
  split
  next h =>
    subst d
    rw [spin_commute u j c a]
    exact contracted_val hn hg hu hi hj ha hb' hc hia hib hic hja hjb hjc hab hcd.symm
  rename_i had
  split
  next h =>
    subst c
    rw [spin_commute u i a b]
    exact contracted_val hn hg hu hi hj hb' ha hd hib hia hid hjb hja hjd hab.symm hcd
  rename_i hbc
  have hbd : b = d := by rcases o₁ with h|h|h <;> rcases o₂ with f|f|f <;> grind
  subst d
  rw [spin_commute u i a b,spin_commute u j c b]
  exact contracted_val hn hg hu hi hj hb' ha hc hib hia hic hjb hja hjc hab.symm hcd.symm

end Bilayer.Dynamic.Triad
