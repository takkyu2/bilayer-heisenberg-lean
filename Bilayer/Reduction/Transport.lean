module

public import Bilayer.Reduction.Fixed

/-! Symmetries in the checkerboard coordinates.  Every map transports
the oriented list of all five bonds as well as its coefficients. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator firstSite lastSite amount)
open Bilayer.RP (displacement)
set_option maxHeartbeats 1400000
variable {n : ℕ}

theorem move_pair (e : Equiv.Perm (Vertex n)) (x y : Vertex n) :
    MovesOp e (Bilayer.Pole.joint x y) (Bilayer.Pole.joint (e x) (e y)) := by
  unfold Bilayer.Pole.joint Instrument.piece
  exact (((MovesOp.edge e x y).add (.edge e y x)).smul _ |>.add
    (((MovesOp.edge e x x).mul (.edge e y y)).smul _)).sub
      (((MovesOp.edge e x x).add (.edge e y y)).smul _)

def extend (e : Equiv.Perm (Rung n)) : Equiv.Perm (Vertex n) :=
  e.prodCongr (Equiv.refl _)

theorem World.spatial (w : World) (e : Equiv.Perm (Rung w.L)) (d : Equiv.Perm (Fin 5))
    (hd : d 0 = 0)
    (h : ∀ (r : Rung w.L) (k : Fin 5),
      e (r-displacement w.L k) = e r - displacement w.L (d k)) :
    move (extend e) w.ψ = w.ψ := by
  apply w.fixed
  unfold operator
  apply MovesOp.sum (e.prodCongr d)
  rintro ⟨r,k⟩
  have ha : amount w.g (e.prodCongr d (r,k)) = amount w.g (r,k) := by
    change (if d k = 0 then max w.g 0 else Bilayer.cost w.L) =
      (if k = 0 then max w.g 0 else Bilayer.cost w.L)
    have he : d k = 0 ↔ k = 0 := (congrArg (d k = ·) hd.symm).to_iff.trans d.injective.eq_iff
    simp only [he]
  rw [ha]
  apply MovesOp.smul
  simpa only [Bilayer.Pole.term,firstSite,lastSite,extend,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,h] using move_pair (extend e) (firstSite (n:=w.L) (r,k)) (lastSite (r,k))

def switch (n : ℕ) : Equiv.Perm (Vertex n) :=
  (Bilayer.RP.flip_involutive .layer).toPerm

theorem World.swap_layers (w : World) : move (switch w.L) w.ψ = w.ψ := by
  apply w.fixed
  unfold operator
  apply MovesOp.sum (Bilayer.RP.swapLinks .layer)
  intro e
  change MovesOp _ _ ((amount w.g (Bilayer.RP.flipLink .layer e) : ℂ) •
    Bilayer.Pole.term (Bilayer.RP.flipLink .layer e))
  rw [Bilayer.Pole.term_flip,Bilayer.Pole.amount_flip]
  exact MovesOp.smul _ (move_pair _ _ _)

def turnAt (z : Cell) (n : ℕ) : Equiv.Perm (Vertex n) :=
  let base := extend (Equiv.addLeft (Bilayer.wrap n z))
  if Bilayer.shade (Bilayer.wrap n z) then base.trans (switch n) else base

theorem World.at_cell (w : World) (z : Cell) : move (turnAt z w.L) w.ψ = w.ψ := by
  have he := w.spatial (Equiv.addLeft (Bilayer.wrap w.L z)) (Equiv.refl _) rfl
    (fun r k => by simp [add_sub_assoc])
  unfold turnAt
  dsimp only
  split
  · change move (switch w.L) (move _ w.ψ) = w.ψ
    rw [he,w.swap_layers]
  exact he

theorem shade_plus (n : ℕ) (a b : Rung n) :
    Bilayer.shade (a+b) = (Bilayer.shade a ^^ Bilayer.shade b) := by
  rw [Bilayer.shade,map_add]
  unfold Bilayer.shade
  generalize Bilayer.tone n a = x
  generalize Bilayer.tone n b = y
  fin_cases x <;> fin_cases y <;> decide

theorem turnAt_point (n : ℕ) (z x : Cell) :
    turnAt z n (vertex n x) = vertex n (z+x) := by
  unfold turnAt vertex
  rw [map_add,shade_plus]
  dsimp only
  split <;> rename_i h
  · rw [h]
    simp [extend,switch,Bilayer.RP.flipSite,Bilayer.RP.flipPoint]
  · simp [h,extend]

end XY.Square.Layers
