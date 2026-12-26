module

public import Bilayer.Fourth.Compare

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open scoped BigOperators
open Dynamic.Lin
variable {u : Wave (box n g)}
variable {a b c d e f x : Addr}


/-! # A coefficient list for the product of three spin scalar products -/

def combined (a b c d e f : Addr) :=
  if a=b then mul 3 (Lin.f c d e f)
  else if c=d then mul 3 (Lin.f a b e f)
  else if e=f then mul 3 (Lin.f a b c d)
  else if a=c then chain a b d e f
  else if b=c then chain b a d e f
  else if a=d then chain a b c e f
  else if b=d then chain b a c e f
  else if c=e then chain c f d a b
  else if d=e then chain d f c a b
  else if c=f then chain c e d a b
  else if d=f then chain d e c a b
  else if a=e then chain a b f c d
  else if b=e then chain b a f c d
  else if a=f then chain a b e c d
  else chain b a e c d

theorem read_joined (hn : 12 < side n) (hu : mass u = 1)
    (ha : Near a) (hb : Near b) (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f) :
    Matches u (combined a b c d e f) (fun p => joined (oneD u) (twoD u)
      (view p a) (view p b) (view p c) (view p d) (view p e) (view p f)) := by
  unfold combined joined
  refine Matches.test hn ha hb (Matches.three (Matches.pair hn hu c d e f)) ?_
  refine Matches.test hn hc hd (Matches.three (Matches.pair hn hu a b e f)) ?_
  refine Matches.test hn he hf (Matches.three (Matches.pair hn hu a b c d)) ?_
  refine Matches.test hn ha hc (read_chain hn hu ha hb hd he hf) ?_
  refine Matches.test hn hb hc (read_chain hn hu hb ha hd he hf) ?_
  refine Matches.test hn ha hd (read_chain hn hu ha hb hc he hf) ?_
  refine Matches.test hn hb hd (read_chain hn hu hb ha hc he hf) ?_
  refine Matches.test hn hc he (read_chain hn hu hc hf hd ha hb) ?_
  refine Matches.test hn hd he (read_chain hn hu hd hf hc ha hb) ?_
  refine Matches.test hn hc hf (read_chain hn hu hc he hd ha hb) ?_
  refine Matches.test hn hd hf (read_chain hn hu hd he hc ha hb) ?_
  refine Matches.test hn ha he (read_chain hn hu ha hb hf hc hd) ?_
  refine Matches.test hn hb he (read_chain hn hu hb ha hf hc hd) ?_
  refine Matches.test hn ha hf (read_chain hn hu ha hb he hc hd) ?_
  exact read_chain hn hu hb ha he hc hd

theorem shares.view_of (p : Pose n) (h : shares x a b c) :
    shares (view p x) (view p a) (view p b) (view p c) := by
  rcases h with rfl | rfl | rfl <;> simp [shares]

theorem read_product (hn : 12 < side n) (hu : mass u = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (hv : aligned z u) (h₁ : shares x a b c) (h₂ : shares x d e f)
    (ha : Near a) (hb : Near b) (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f) :
    Matches u (combined a b c d e f) (fun p => 3 * prodR
      (X (view p c) (scalar (view p a) (view p b) u))
      (X (view p d) (scalar (view p e) (view p f) u))) := by
  unfold Matches
  have h := read_joined hn hu ha hb hc hd he hf
  unfold Matches at h
  rw [h]
  refine expect_congr rfl fun p _ => ?_
  refine (joined_eq (P:=box n g) (h₁.view_of p) (h₂.view_of p) u).symm.trans ?_
  erw [triple,X_adj,three_axes hz (hv.scalar' _ _) (hv.scalar' _ _)]

end Bilayer.Dynamic.Fourth
