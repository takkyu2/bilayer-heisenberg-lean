module

public import Bilayer.Arc

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.RP
open Zigzag

/-! # The three families of bond cuts of a bilayer torus -/

abbrev Link (P : Period) := Cells P × Fin 5

def graph (P : Period) : Graph (Site P) (Link P) where
  src e := (e.1,false)
  dst e := (e.1 - q P (step P e.2), true)
  w e := P.w e.2
  nn e := P.nn e.2

variable {n : ℕ} {g : ℝ}

inductive Wall (n : ℕ)
  | layer
  | x (c : Coord n)
  | y (c : Coord n)

def flipPoint : Wall n → Rung n → Rung n
  | .layer, r => r
  | .x c, r => (turn c r.1,r.2)
  | .y c, r => (r.1,turn c r.2)

def flipSite (M : Wall n) (i : Rung n × Bool) := (flipPoint M i.1,!i.2)

def bank : Wall n → (Rung n × Bool) → Bool
  | .layer, i => shade i.1 ^^ i.2
  | .x c, i => leftArc c i.1.1
  | .y c, i => leftArc c i.1.2

/-- Orientation always points from one colour to the other. -/
def turnDir : Wall n → Fin 5 → Fin 5
  | .layer => ![0,3,4,1,2]
  | .x _ => ![0,1,4,3,2]
  | .y _ => ![0,3,2,1,4]

@[simp] theorem flipPoint_flipPoint (M : Wall n) (r : Rung n) :
    flipPoint M (flipPoint M r) = r := by
  cases M <;> simp [flipPoint]

theorem flip_involutive (M : Wall n) : Function.Involutive (flipSite M) := by
  intro x; simp [flipSite]

theorem bank_flip (M : Wall n) (i : Rung n × Bool) :
    bank M (flipSite M i) = !bank M i := by
  cases M <;> simp [bank,flipSite,flipPoint]

theorem dir_involutive (M : Wall n) : Function.Involutive (turnDir M) := by
  intro d; cases M <;> fin_cases d <;> rfl

def displacement (n : ℕ) : Fin 5 → Rung n := ![(0,0),(1,0),(0,1),(-1,0),(0,-1)]

theorem step_eq (n : ℕ) (g : ℝ) (d : Fin 5) :
    q (box n g) (step (box n g) d) = displacement n d := by
  change wrap n (step (box n g) d) = _
  fin_cases d <;> norm_num [box,step,wrap,displacement]

theorem shade_step (n : ℕ) (r : Rung n) {d : Fin 5} (hd : d ≠ 0) :
    shade (r-displacement n d) = !shade r := by
  rw [sub_eq_add_neg]
  apply change_shade
  rw [map_neg,← step_eq n 0]
  fin_cases d
  · exact (hd rfl).elim
  · change -tone n (ex n) = 1
    rw [tone_ex]; decide
  · change -tone n (ey n) = 1
    rw [tone_ey]; decide
  · erw [box_step_3 n 0, map_neg,tone_ex,neg_neg]
  · erw [box_step_4 n 0, map_neg,tone_ey,neg_neg]

theorem translate_flip (M : Wall n) (r : Rung n) (d : Fin 5) :
    flipPoint M (r-displacement n d) - displacement n (turnDir M d) = flipPoint M r := by
  cases M <;> fin_cases d <;> ext <;>
    simp [displacement,flipPoint,turnDir,turn] <;> abel

def flipLink (M : Wall n) (e : Rung n × Fin 5) :=
  (flipPoint M (e.1 - displacement n e.2), turnDir M e.2)

theorem flipLink_inv (M : Wall n) : Function.Involutive (flipLink M) := by
  rintro ⟨r,d⟩
  simp only [flipLink,translate_flip,flipPoint_flipPoint,dir_involutive M d]

def swapLinks (M : Wall n) := (flipLink_inv M).toPerm

theorem flip_fixed (M : Wall n) (r : Rung n) (d : Fin 5)
    (h : bank M (r,false) ≠ bank M (r-displacement n d,true)) :
    flipLink M (r,d) = (r,d) := by
  have h' : flipPoint M r = r - displacement n d ∧ turnDir M d = d := by
    cases M with
    | layer =>
      by_cases hd : d = 0
      · subst d
        exact ⟨(sub_zero r).symm, rfl⟩
      · simp [bank,shade_step n r hd] at h
    | _ =>
      fin_cases d <;>
        simp [bank,displacement,flipPoint,turnDir,sub_neg_eq_add,Prod.ext_iff] at h ⊢
      all_goals first | exact arc_cross _ _ h | exact arc_cross_minus _ _ h
  simp [flipLink, ← h'.1, h'.2]


abbrev kept (M : Wall n) := Retained (bank M)

def torus (n : ℕ) (g : ℝ) : Graph (Rung n × Bool) (Rung n × Fin 5) where
  src e := (e.1,false)
  dst e := (e.1 - displacement n e.2,true)
  w e := (box n g).w e.2
  nn e := (box n g).nn e.2

theorem torus_eq (n : ℕ) (g : ℝ) : torus n g = graph (box n g) := by
  have h : (torus n g).dst = (graph (box n g)).dst := by
    funext e
    exact congrArg (fun z : Rung n => (e.1-z,true)) (step_eq n g e.2).symm
  exact congrArg (fun d => Graph.mk (torus n g).src d (torus n g).w (torus n g).nn) h

def mirror (M : Wall n) (g : ℝ) : Cut (torus n g) (kept M) where
  splitSites := halves (flipSite M) (bank M) (flip_involutive M) (bank_flip M)
  mirror := swapLinks M
  invariant := by
    rintro ⟨r,d⟩
    change (box n g).w (turnDir M d) = (box n g).w d
    cases M <;> fin_cases d <;> rfl
  mirror_src := by
    rintro ⟨r,d⟩
    exact halves_mirror (flipSite M) (bank M) (flip_involutive M) (bank_flip M)
      (r-displacement n d,true)
  mirror_dst := by
    rintro ⟨r,d⟩
    have hd : (torus n g).dst (swapLinks M (r,d)) = (flipPoint M r,true) :=
      congrArg (fun z : Rung n => (z,true)) (translate_flip M r d)
    rw [hd]
    exact halves_mirror (flipSite M) (bank M) (flip_involutive M) (bank_flip M) (r,false)
  fixed := by
    rintro ⟨r,d⟩ h
    unfold across at h
    rw [halves_left,halves_left] at h
    exact flip_fixed M r d h

def through (e : Rung n × Fin 5) : Wall n :=
  ![Wall.layer,Wall.x e.1.1,Wall.y e.1.2,Wall.x (e.1.1+1),Wall.y (e.1.2+1)] e.2

theorem meets (g : ℝ) (e : Rung n × Fin 5) : (mirror (through e) g).meets e := by
  rcases e with ⟨r,d⟩
  unfold Cut.meets across
  simp only [mirror, halves_left]
  change bank (through (r,d)) (r,false) ≠ bank (through (r,d)) (r-displacement n d,true)
  fin_cases d <;> simp [through,bank,displacement,sub_neg_eq_add, show ((0,0) : Rung n) = 0 from rfl]
  · exact arc_seam _
  · exact arc_seam _
  · have h := (arc_seam (n := n) (r.1+1)).symm
    rw [show r.1+1-1 = r.1 by abel] at h
    exact h
  · have h := (arc_seam (n := n) (r.2+1)).symm
    rw [show r.2+1-1 = r.2 by abel] at h
    exact h

theorem real_domination {u : Zigzag.Vector (Site (box n g))}
    (hu : normSq u = 1) (d : Link (box n g) → ℝ) :
    ∃ v, normSq v = 1 ∧
      objective (graph (box n g)) 1 0 v 0 ≤ objective (graph (box n g)) 1 0 u d := by
  apply domination (G := graph (box n g)) (fun e : Link (box n g) => kept (through e)) _ u d hu
  intro e
  erw [← torus_eq n g]
  exact ⟨mirror (through e) g,meets g e⟩

end Bilayer.RP
