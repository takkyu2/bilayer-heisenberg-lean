module

public import Bilayer.Six.Read

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

def hits (a b c d e f : Addr) : Prop :=
  shares a d e f ∨ shares b d e f ∨ shares c d e f

instance (a b c d e f : Addr) : Decidable (hits a b c d e f) := by
  unfold hits shares
  infer_instance

theorem contacts (h : hits a b c d e f) :
    ∃ x, shares x a b c ∧ shares x d e f := by
  rcases h with h|h|h
  · exact ⟨_,Or.inl rfl,h⟩
  · exact ⟨_,Or.inr (Or.inl rfl),h⟩
  · exact ⟨_,Or.inr (Or.inr rfl),h⟩

/-- Exact even when the two triples have no common site. -/
def product (a b c d e f : Addr) : Lin :=
  if a=b then revive (Lin.mul 3 (Lin.f c d e f))
  else if e=f then revive (Lin.mul 3 (Lin.f a b c d))
  else if hits a b c d e f then revive (combined a b c d e f)
  else if [a,b,c,d,e,f].Nodup then Lin.c (2*key a b c d e f+1)
  else Lin.c (2*basic a b c d e f+1)

theorem triple_loop (w : Wave P) (i j k l m : Site P) :
    3 * twoD w j k l m = triple w i i j k l m := by
  simp only [triple,scalar_eq,LinearMap.add_apply,one_apply_eq_self,add_left,twoD,scalar_adj]
  ring

theorem triple_loop_end (w : Wave P) (i j k l m : Site P) :
    3 * twoD w j k l m = triple w j k l m i i := by
  rw [Fourth.reverse]
  unfold twoD
  rw [prodR_comm]
  exact triple_loop w _ _ _ _ _

theorem product_val (hn : 12 < side n) (hu : mass u = 1)
    (ha : Near a) (hb : Near b) (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f) :
    val u (product a b c d e f) = T u a b c d e f := by
  unfold product
  split
  · rename_i hab
    subst b
    rw [val_revive]
    have h := Matches.three (Matches.pair hn hu c d e f)
    unfold Matches at h
    rw [h,T]
    refine expect_congr rfl fun p _ => ?_
    exact triple_loop u _ _ _ _ _
  split
  · rename_i hef
    subst f
    rw [val_revive]
    have h := Matches.three (Matches.pair hn hu a b c d)
    unfold Matches at h
    rw [h,T]
    refine expect_congr rfl fun p _ => ?_
    exact triple_loop_end u _ _ _ _ _
  split
  · rename_i hx
    obtain ⟨x,h₁,h₂⟩ := contacts hx
    have h := read_joined hn hu ha hb hc hd he hf
    unfold Matches at h
    rw [val_revive,h,T]
    exact expect_congr rfl fun p _ => (joined_eq (h₁.view_of p) (h₂.view_of p) u).symm
  split
  · rename_i h
    rw [val_c,name_long,read_key hn ha hb hc hd he hf h,Int.cast_one,mul_one]
  rw [val_c,name_long,read_basic,Int.cast_one,mul_one]

end Bilayer.Dynamic.Six
