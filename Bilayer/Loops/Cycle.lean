module

public import Bilayer.Loops.Remove

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

def loops : Pairs → Pairs → ℕ
  | [], _ => 1
  | (a,b)::T, V =>
    let (c,U) := pick a V
    if b == c then 3 * loops T U
    else let (d,W) := pick b U; loops T ((c,d)::W)

theorem trace_formula (f : ℕ → R) {T V : Pairs}
    (hs : (ends T).Perm (ends V)) (hd : clearOf f T) :
    form (chord f T) (chord f V) = (loops T V : ℂ) := by
  induction T generalizing V with
  | nil =>
    cases V with
    | nil =>
      simp only [chord,loops,Nat.cast_one]
      exact (form_ket 0 0).trans (ite_eq_left rfl)
    | cons p V => cases p; simp [ends] at hs
  | cons p T ih =>
    obtain ⟨a,b⟩ := p
    rw [ends] at hs
    have hp := pick_ok f (hs.mem_iff.mp List.mem_cons_self)
    obtain ⟨c,U,e⟩ : ∃ c U, pick a V = (c,U) := ⟨_,_,rfl⟩
    simp only [e] at hp
    have hk := List.Perm.cons_inv (hs.trans hp.1)
    simp only [clearOf,ends,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hd
    have hab := hd.1.1
    rw [chord,hp.2,form_trace,loops,e]
    by_cases hb : b = c
    · subst c
      have he := List.Perm.cons_inv hk
      have x : Clear (f a) (chord f U) := clear_tail (fun h => hd.1.2 ((he.map f).mem_iff.mpr h))
      have y : Clear (f b) (chord f U) := clear_tail (fun h => hd.2.1 ((he.map f).mem_iff.mpr h))
      simp only [beq_self_eq_true,ite_true,trace_metric hab x y,
        form_smul_right,ih he hd.2.2,Nat.cast_mul,Nat.cast_ofNat]
    obtain ⟨d,W,e'⟩ : ∃ d W, pick b U = (d,W) := ⟨_,_,rfl⟩
    have hU := pick_ok f (T:=U) (a:=b)
      ((List.mem_cons.mp (hk.mem_iff.mp List.mem_cons_self)).resolve_left hb)
    simp only [e'] at hU
    have ha : (ends T).Perm (c::d::ends W) := List.Perm.cons_inv
      ((hk.trans (hU.1.cons c)).trans (List.Perm.swap ..))
    have hc := (ha.map f).cons (f b) |>.cons (f a)
    have hnd := hc.nodup_iff.mp (show (f a :: f b :: (ends T).map f).Nodup by
      simp only [List.nodup_cons,List.mem_cons,not_or]; exact hd)
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hnd
    obtain ⟨⟨_,hac,had,hA⟩,⟨hbc,hbd,hB⟩,_⟩ := hnd
    simp only [beq_iff_eq,ite_eq_right hb,e',hU.2,← mul_assoc,
      metric_join hab hac hbc had hbd (clear_tail hA) (clear_tail hB)]
    exact ih (V:=(c,d)::W) ha hd.2.2

end Bilayer.Triplet.Cluster.Diagram.Loops
