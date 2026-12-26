module

public import Bilayer.Fourth.Mean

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


theorem Matches.test (hn : 12 < side n) (hx : Near x) (hy : Near a) {A B : Lin} {h k : Pose n → ℝ}
    (ha : Matches u A h) (hb : Matches u B k) :
    Matches u (if x=a then A else B) (fun p => @ite ℝ (view p x = view p a)
      ((inferInstance : DecidableEq (Site (box n g))) (view p x) (view p a)) (h p) (k p)) := by
  by_cases hh : x=a
  · subst a
    simpa using ha
  have hne (p : Pose n) : (view p x : Site (box n g)) ≠ view p a :=
    fun eq => hh ((view_inj hn _ hx hy).mp eq)
  rw [ite_eq_right hh]
  convert hb using 1
  funext p
  apply ite_eq_right
  exact hne p

def halves (a b c e f : Addr) : Lin :=
  if b = c then diff (mul 3 (s e f)) (mul 2 (Lin.f a b e f)) else Lin.f b c e f

def rays (a b c d : Addr) : Lin :=
  diff (halves a b c a d ++ halves a c d a b) (halves a b d a c)

def chain (a b c e f : Addr) : Lin :=
  if b = c then diff (mul 3 (s e f)) (mul 2 (Lin.f a b e f))
  else if e=a then rays a b c f
  else if f=a then rays a b c e
  else if e=b then diff (rays b c a f ++ Lin.f b c e f) (Lin.f c a e f)
  else if f=b then diff (rays b c a e ++ Lin.f b c e f) (Lin.f c a e f)
  else if e=c then diff (rays c a b f ++ Lin.f b c e f) (Lin.f a b e f)
  else if f=c then diff (rays c a b e ++ Lin.f b c e f) (Lin.f a b e f)
  else Lin.f b c e f

open Matches
variable (hn : 12 < side n) (hu : mass u = 1)
include hn hu

theorem read_halves (hb : Near b) (hc : Near c) (a e f : Addr) :
    Matches u (halves a b c e f) (fun p => anticom (oneD u) (twoD u)
      (view p a) (view p b) (view p c) (view p e) (view p f)) := by
  unfold halves anticom
  have hl := Matches.test hn hb hc (Matches.sub (Matches.three (Matches.one hu e f)) (Matches.two (Matches.pair hn hu a b e f))) (Matches.pair hn hu b c e f)
  exact hl

theorem read_rays (hb : Near b) (hc : Near c) (hd : Near d) (a : Addr) :
    Matches u (rays a b c d) (fun p => star (oneD u) (twoD u)
      (view p a) (view p b) (view p c) (view p d)) := by
  unfold rays star
  exact Matches.sub (Matches.add (read_halves hn hu hb hc a a d) (read_halves hn hu hc hd a a b))
    (read_halves hn hu hb hd a a c)

theorem read_chain (ha : Near a) (hb : Near b) (hc : Near c) (he : Near e) (hf : Near f) :
    Matches u (chain a b c e f) (fun p => path (oneD u) (twoD u)
      (view p a) (view p b) (view p c) (view p e) (view p f)) := by
  unfold chain path
  refine Matches.test hn hb hc (Matches.sub (Matches.three (Matches.one hu e f)) (Matches.two (Matches.pair hn hu a b e f))) ?_
  refine Matches.test hn he ha (read_rays hn hu hb hc hf a) ?_
  refine Matches.test hn hf ha (read_rays hn hu hb hc he a) ?_
  refine Matches.test hn he hb (Matches.sub (Matches.add (read_rays hn hu hc ha hf b)
    (Matches.pair hn hu b c e f)) (Matches.pair hn hu c a e f)) ?_
  refine Matches.test hn hf hb (Matches.sub (Matches.add (read_rays hn hu hc ha he b)
    (Matches.pair hn hu b c e f)) (Matches.pair hn hu c a e f)) ?_
  refine Matches.test hn he hc (Matches.sub (Matches.add (read_rays hn hu ha hb hf c)
    (Matches.pair hn hu b c e f)) (Matches.pair hn hu a b e f)) ?_
  exact Matches.test hn hf hc (Matches.sub (Matches.add (read_rays hn hu ha hb he c)
    (Matches.pair hn hu b c e f)) (Matches.pair hn hu a b e f)) (Matches.pair hn hu b c e f)

end Bilayer.Dynamic.Fourth
