module

public import Bilayer.Six.Away

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
namespace Reduce
variable {a b c d e f : Pin} {A B C D : Bond} {x y z : Expr}
variable {hn : 12 < side n} {hu : mass u = 1}
set_option maxHeartbeats 1800000

def volume (a b c d e f : Pin) :=
  Lin.diff (three (a,d) (b,f) (c,e)) (three (a,d) (b,e) (c,f)) ++
  Lin.diff (three (a,e) (b,d) (c,f)) (three (a,e) (b,f) (c,d)) ++
  Lin.diff (three (a,f) (b,e) (c,d)) (three (a,f) (b,d) (c,e))

theorem volume_val (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hd : far a b c (d,e)) (hf : far a b c (d,f))
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    val u (volume a b c d e f) = readOp hn u (twist a b c * twist d e f) := by
  have he : twist a b c * twist d e f =
      rod (a,d) * rod (b,f) * rod (c,e) - rod (a,d) * rod (b,e) * rod (c,f) +
      rod (a,e) * rod (b,d) * rod (c,f) - rod (a,e) * rod (b,f) * rod (c,d) +
      rod (a,f) * rod (b,e) * rod (c,d) - rod (a,f) * rod (b,d) * rod (c,e) := by
    obtain ⟨_,_,hbd,hbe,hcd,hce⟩ := hd
    obtain ⟨_,_,_,hbf,_,hcf⟩ := hf
    funext P i
    exact chir_product (i.injective.ne hab) (i.injective.ne hbd) (i.injective.ne hbe)
      (i.injective.ne hbf) (i.injective.ne hcd) (i.injective.ne hce) (i.injective.ne hcf)
      (i.injective.ne hde) (i.injective.ne hdf) (i.injective.ne hef)
  simp only [volume,val_append,val_diff,three_val hn hu,he,read_sub,read_add]
  ring

theorem far_hook (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : far a b c (d,e)) (hf : far a b c (d,f))
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    val u (volume a b c d e f) =
      readOp hn u (twist a b c * rod (d,e) * rod (d,f)) := by
  have h : far a b c (e,f) :=
    ⟨hd.2.1,hf.2.1,hd.2.2.2.1,hf.2.2.2.1,hd.2.2.2.2.2,hf.2.2.2.2.2⟩
  rw [volume_val hn hu hab hd hf hde hdf hef,twist_eq d e f,mul_sub,read_sub,
    quiet hn u hab hac hbc _ (far_commutes hab hac hbc h),sub_zero,mul_assoc]

theorem loop (a : Pin) : rod (a,a) = 1+1+1 := by
  funext P i
  exact scalar_eq _

def twoFar (a b c d e f : Pin) :=
  if d=e ∨ d=f ∨ e=f then ([] : Lin) else volume a b c d e f

theorem twoFar_val (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hd : far a b c (d,e)) (hf : far a b c (d,f)) :
    val u (twoFar a b c d e f) =
      readOp hn u (twist a b c * rod (d,e) * rod (d,f)) := by
  rw [twoFar]
  split
  · rw [val_nil]
    symm
    apply off hn u hab hac hbc hd hf
    rename_i h
    rcases h with h|h|h
    · subst e
      rw [loop]
      exact ((Commute.one_left _).add_left (Commute.one_left _)).add_left (Commute.one_left _)
    · subst f
      rw [loop]
      exact ((Commute.one_right _).add_right (Commute.one_right _)).add_right (Commute.one_right _)
    · subst f
      exact Commute.refl _
  rename_i h
  push Not at h
  exact far_hook hn hu hab hac hbc hd hf h.1 h.2.1 h.2.2


end Reduce
end Bilayer.Dynamic.Six
