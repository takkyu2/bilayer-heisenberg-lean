module

public import Bilayer.Six.Projectors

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

def weight (s : Bool) (zero one : Lin) : Lin :=
  Lin.mul (constant s) zero ++ Lin.mul (sign s) one

theorem weight_val (s : Bool) (zero one : Lin) :
    val u (weight s zero one) = (constant s:ℝ)*val u zero + (sign s:ℝ)*val u one := by
  rw [weight,val_append,val_mul,val_mul]

def joint (s t r : Bool) (a b c d e f : Addr) : Lin :=
  weight s
    (weight t
      (weight r (revive (Lin.c 0)) (revive (Lin.s e f)))
      (weight r (revive (Lin.s c d)) (revive (Lin.f c d e f))))
    (weight t
      (weight r (revive (Lin.s a b)) (revive (Lin.f a b e f)))
      (weight r (revive (Lin.f a b c d)) (product a b c d e f)))

def measure (w : Wave P) (s t r : Bool) (i j k l x y : Site P) :=
  prodR w (chooseSpin s i j (chooseSpin t k l (chooseSpin r x y w)))

theorem measure_eq {w : Wave P} (hw : mass w = 1) (s t r : Bool) (i j k l x y : Site P) :
    measure w s t r i j k l x y =
      (constant s:ℝ) * ((constant t:ℝ) *
        ((constant r:ℝ)*1 + (sign r:ℝ)*oneD w x y) +
        (sign t:ℝ)*((constant r:ℝ)*oneD w k l + (sign r:ℝ)*twoD w k l x y)) +
      (sign s:ℝ) * ((constant t:ℝ) *
        ((constant r:ℝ)*oneD w i j + (sign r:ℝ)*twoD w i j x y) +
        (sign t:ℝ)*((constant r:ℝ)*twoD w i j k l + (sign r:ℝ)*triple w i j k l x y)) := by
  unfold measure
  simp only [on_right,← scalar_adj]
  simp only [oneD,avg,triple,twoD,← scalar_adj,prodR_self,hw]

theorem joint_val (hn : 12 < side n) (hu : mass u = 1)
    (ha : Near a) (hb : Near b) (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f)
    (s t r : Bool) : val u (joint s t r a b c d e f) =
      𝔼 p : Pose n, measure u s t r (view p a) (view p b) (view p c)
        (view p d) (view p e) (view p f) := by
  have hm (p : Pose n) := measure_eq hu s t r (view p a) (view p b) (view p c)
    (view p d) (view p e) (view p f)
  simp only [joint,weight_val,val_revive,Lin.val_s hu,Lin.val_f hn hu,Lin.val_c,
    obs_unit,product_val hn hu ha hb hc hd he hf,S,F,T,
    hm,expect_add_distrib,← mul_expect,expect_const univ_nonempty]
  norm_num

theorem joint_nonneg (hn : 12 < side n) (hu : mass u = 1)
    (ha : Near a) (hb : Near b) (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f)
    (hs : [a,b,c,d,e,f].Nodup) (s t r : Bool) :
    0 ≤ val u (joint s t r a b c d e f) := by
  rw [joint_val hn hu ha hb hc hd he hf]
  refine expect_nonneg fun p _ => for_six _ _ _ ?_ _
  change [view p a,view p b,view p c,view p d,view p e,view p f].Nodup
  simpa [view_inj hn p ha hb,view_inj hn p ha hc,view_inj hn p ha hd,
    view_inj hn p ha he,view_inj hn p ha hf,view_inj hn p hb hc,
    view_inj hn p hb hd,view_inj hn p hb he,view_inj hn p hb hf,
    view_inj hn p hc hd,view_inj hn p hc he,view_inj hn p hc hf,
    view_inj hn p hd he,view_inj hn p hd hf,view_inj hn p he hf] using hs

end Bilayer.Dynamic.Six
