module

public import Bilayer.Reduction.Motion
public import Bilayer.Reduction.Isotropic
public import Bilayer.Layer.Sheet
public import XXZ.BandsOrbit

/-! All physical moments with a fixed displacement agree under translations, layer exchange and point symmetries. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer (Rung)
open Bilayer.Pole (Bond operator firstSite lastSite amount)
open Bilayer.RP (displacement)
open Pulse.Iso


set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}

theorem World.operator_spatial (w : World) (e : Equiv.Perm (Rung w.L)) (d : Equiv.Perm (Fin 5))
    (hd : d 0 = 0)
    (h : ∀ (r : Rung w.L) (k : Fin 5),
      e (r-displacement w.L k) = e r - displacement w.L (d k)) :
    MovesOp (extend e) (operator w.L w.g) (operator w.L w.g) := by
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

theorem World.operator_switch (w : World) : MovesOp (switch w.L) (operator w.L w.g) (operator w.L w.g) := by
  unfold operator
  apply MovesOp.sum (Bilayer.RP.swapLinks .layer)
  intro e
  change MovesOp _ _ ((amount w.g (Bilayer.RP.flipLink .layer e) : ℂ) •
    Bilayer.Pole.term (Bilayer.RP.flipLink .layer e))
  rw [Bilayer.Pole.term_flip,Bilayer.Pole.amount_flip]
  exact MovesOp.smul _ (move_pair _ _ _)

theorem permuted_data (e : Equiv.Perm (Vertex w.L))
    (h : MovesOp e (operator w.L w.g) (operator w.L w.g)) (i j : Vertex w.L) (k : ℕ) :
    Bilayer.Dynamic.data w.u (e i) (e j) k = Bilayer.Dynamic.data w.u i j k := by
  have hz (i) : MovesOp e (spin i .z) (spin (e i) .z) := by
    have he (b) : MovesOp e (ladder i b) (ladder (e i) b) := by
      simpa using MovesOp.word e [(i,b)]
    exact ((he _).mul (he _)).sub ((he _).mul (he _))
  have hp : MovesOp e (Bilayer.Pole.shifted w.u) (Bilayer.Pole.shifted w.u) :=
    h.add ((MovesOp.one _).smul _)
  have hu := ((hz i).mul ((hp.pow k).mul (hz j))).expectation w.ψ
  rw [w.fixed e h] at hu
  apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
  rw [← spectral_z w,← spectral_z w,spectral,spectral,hu]

def center (n : ℕ) : Vertex n := (0,false)

theorem translation_data (w : World) (a i : Vertex w.L) (k : ℕ) :
    Bilayer.Dynamic.data w.u (a.1+i.1,a.2 ^^ i.2) a k =
      Bilayer.Dynamic.data w.u i (center w.L) k := by
  obtain ⟨r,b⟩ := a
  have h := w.operator_spatial (Equiv.addLeft r) (Equiv.refl _) rfl
    (fun x d => by simp [add_sub_assoc])
  have he := permuted_data (w:=w) _ h i (center w.L) k
  simp only [center,extend,Equiv.prodCongr_apply,Prod.map,Equiv.coe_addLeft,Equiv.refl_apply,
    add_zero] at he
  cases b
  · simpa only [Bool.false_xor] using! he
  have ht := permuted_data (w:=w) _ w.operator_switch (r+i.1,i.2) (r,false) k
  simpa [switch,Bilayer.RP.flipSite,Bilayer.RP.flipPoint,center] using! ht.trans he

def relative (w : World) (k : ℕ) (b : Bool) (x : Cell) :=
  Bilayer.Dynamic.data w.u (Bilayer.wrap w.L x,b) (center w.L) k

theorem shape (w : World) (k : ℕ) (b : Bool) :
    Bands.SquareSym (relative w k b) := by
  constructor
  · intro i j
    have h : MovesOp (extend (reverseY w.L)) (operator w.L w.g) (operator w.L w.g) := by
      apply w.operator_spatial _ (Equiv.swap 2 4) (by decide)
      rintro ⟨a,b⟩ k
      have hs : (Equiv.swap (2 : Fin 5) 4 : Fin 5 → Fin 5) = ![0,1,4,3,2] := by
        funext i; fin_cases i <;> rfl
      rw [hs]
      fin_cases k <;> simp [reverseY,displacement,Prod.ext_iff] <;> abel
    have he := permuted_data (w:=w) _ h (Bilayer.wrap w.L (i,j),b) (center w.L) k
    simpa [relative,center,extend,reverseY,Bilayer.wrap,Prod.map] using! he
  intro i j
  let d : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
  have h : MovesOp (extend (diagonal w.L)) (operator w.L w.g) (operator w.L w.g) := by
    apply w.operator_spatial _ d (by decide)
    rintro ⟨a,b⟩ k
    fin_cases k <;> rfl
  exact permuted_data (w:=w) _ h (Bilayer.wrap w.L (i,j),b) (center w.L) k

end XY.Square.Layers
