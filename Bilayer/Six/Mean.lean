module

public import Bilayer.Fourth.Row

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

/-- Average of three, possibly intersecting, scalar bonds in the indicated order. -/
def T (u : Wave (box n g)) (a b c d e f : Addr) :=
  𝔼 p : Pose n, triple u (view p a) (view p b) (view p c) (view p d) (view p e) (view p f)

theorem T_join (u : Wave (box n g)) (r a b c d e f : Addr) :
    T u (join r a) (join r b) (join r c) (join r d) (join r e) (join r f) =
      T u a b c d e f := by
  exact Fintype.expect_equiv (reroot r) _ _ fun p => by simp only [view_join]

theorem T_orient (u : Wave (box n g)) (r : Frame) (a b c d e f : Addr) :
    T u (orient r a) (orient r b) (orient r c) (orient r d) (orient r e) (orient r f) =
      T u a b c d e f := by
  exact Fintype.expect_equiv (reorient r) _ _ fun p => by simp only [view_orient]

theorem T_first (u : Wave (box n g)) (a b c d e f : Addr) :
    T u a b c d e f = T u b a c d e f :=
  expect_congr rfl fun _ _ => Fourth.first ..

theorem T_middle (u : Wave (box n g)) (a b c d e f : Addr) :
    T u a b c d e f = T u a b d c e f :=
  expect_congr rfl fun _ _ => Fourth.middle ..

theorem T_last (u : Wave (box n g)) (a b c d e f : Addr) :
    T u a b c d e f = T u a b c d f e :=
  expect_congr rfl fun _ _ => Fourth.last ..

theorem T_reverse (u : Wave (box n g)) (a b c d e f : Addr) :
    T u a b c d e f = T u e f c d a b :=
  expect_congr rfl fun _ _ => Fourth.reverse ..

theorem T_exchange (hn : 12 < side n) (hc : Near c) (hd : Near d)
    (he : Near e) (hf : Near f) (h : [c,d,e,f].Nodup)
    (u : Wave (box n g)) (a b : Addr) : T u a b c d e f = T u a b e f c d := by
  unfold T
  refine expect_congr rfl fun p _ => ?_
  have h' : [view p c,view p d,view p e,view p f].Nodup := by
    simpa [
      view_inj hn p hc hd,view_inj hn p hc he,view_inj hn p hc hf,view_inj hn p hd he,
      view_inj hn p hd hf,view_inj hn p he hf] using h
  simp at h'
  exact commute_last h'.1.1 (Ne.symm h'.1.2.1) (Ne.symm h'.1.2.2)
    (Ne.symm h'.2.1.1) (Ne.symm h'.2.1.2) _ _ _

end Bilayer.Dynamic.Six
