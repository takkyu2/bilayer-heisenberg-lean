module

public import Bilayer.Compact.Point

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

/-! # Moving and decoding a list of pairs -/

abbrev Pairs := List (ℕ × ℕ)

def sites (w : Pairs) := w.flatMap fun p => [p.1,p.2]

def change (f : ℕ → ℕ) (w : Pairs) := w.map (Prod.map f f)

def decode (w : Pairs) : Net := w.map (Prod.map pt pt)

def sound (c : Chart) (w : Pairs) := (sites w).all (usablePt c.m)

def valid (w : Pairs) := (sites w).all fun u => Nat.ble u 4095

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

theorem sites_change (f : ℕ → ℕ) (w : Pairs) :
    sites (change f w) = (sites w).map f := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [change,List.map_cons,sites,List.flatMap_cons,List.cons_append,List.nil_append,
      Prod.map_fst,Prod.map_snd]
    exact congrArg (fun t => f p.1 :: f p.2 :: t) ih

theorem ends_decode (w : Pairs) : ends (decode w) = (sites w).map pt := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [decode,List.map_cons,sites,ends,List.flatMap_cons,List.cons_append,List.nil_append,
      Prod.map_fst,Prod.map_snd]
    exact congrArg (fun t => pt p.1 :: pt p.2 :: t) ih

theorem ends_mem (w : Pairs) (r : ℕ) : pt r ∈ ends (decode w) ↔ r ∈ sites w := by
  rw [ends_decode,List.mem_map]
  simp [pt_inj.eq_iff]

theorem decode_append (w v : Pairs) : decode (w++v) = decode w ++ decode v := by
  simp [decode]

theorem ok_decode (h : sound c w) : ok c (decode w) := by
  rw [ok,ends_decode,List.all_map]
  exact List.all_eq_true.mpr fun u hu => safe_pt (List.all_eq_true.mp h u hu)

theorem decode_change (w : Pairs) (f : ℕ → ℕ) (g : Cell → Cell)
    (h : ∀ x ∈ sites w, pt (f x) = g (pt x)) :
    decode (change f w) = relabel g (decode w) := by
  simp only [decode,change,relabel,List.map_map]
  apply List.map_congr_left
  intro p hp
  have h₁ := h p.1 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  have h₂ := h p.2 (List.mem_flatMap.mpr ⟨p,hp,by simp⟩)
  simp [Prod.map,h₁,h₂]

theorem decode_turn (h : valid w) :
    decode (change turn w) = relabel Prod.swap (decode w) := by
  apply decode_change
  intro u hu
  have := Nat.ble_eq.mp (List.all_eq_true.mp h u hu)
  exact pt_turn (by omega)

theorem decode_move (hc : limited c) {a b : ℕ} (h : (sites w).all (movable a b)) :
    decode (change (move c a b) w) =
      small c (relabel (fun x => pt a - pt b + x) (decode w)) := by
  rw [decode_change w _ (fun x => c.reduce (pt a - pt b + x)) (fun x hx =>
    pt_move hc (List.all_eq_true.mp h x hx))]
  unfold small
  split
  next e => simp [relabel,Function.comp_def,Prod.map]
  next e => simp [Chart.reduce,e]

end Bilayer.Triplet.Cluster.Diagram.Compact
