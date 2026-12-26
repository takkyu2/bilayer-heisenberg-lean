module

public import XXZ.FilmBox

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open XY XY.Square

variable {t K : ℝ} {n m : ℕ}

/-! Rectangular counterpart of XXZ.FilmSite and XXZ.FilmBond. -/

def rect (n m : ℕ) : Grid n m ≃ Config (Fin n × Fin m) :=
  (Equiv.curry (Fin n) (Fin m) Bool).symm

theorem rect_action (p : Fin m) (h : Fin n) (D : Mat Bool) :
    move (rect n m) (atOne h (atOne p D)) = (View.point Bool ((h,p) : Fin n × Fin m)).op D := by
  rw [atOne_op,atOne_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  constructor
  · intro ht
    constructor
    · intro i hi
      funext q
      exact ht (i,q) (fun e => hi (congrArg Prod.fst e))
    · intro q hq
      exact ht (h,q) (fun e => hq (congrArg Prod.snd e))
  · rintro ⟨hh,hp⟩ ⟨i,q⟩ he
    change x i q = y i q
    by_cases hi : i = h
    · subst i; exact hp q (fun hq => he (Prod.ext rfl hq))
    · exact congrFun (hh i hi) q

def loadRect (n m : ℕ) : Mat (Grid n m) →+* Op (Fin n × Fin m) :=
  (emb _).comp (move (rect n m)).toRingHom

theorem rect_scale (n m : ℕ) (A : Mat (Grid n m)) (c : ℝ) :
    loadRect n m (c • A) = (c : ℂ) • loadRect n m A := by
  change emb _ (move (rect n m) (c • A)) = _
  rw [map_smul,emb_scale]
  rfl

theorem rect_spin (p : Fin m) (h : Fin n) :
    loadRect n m (sideSpin p h 0) = pauliZ ((h,p) : Fin n × Fin m) ∧
    loadRect n m (sideSpin p h 1) = pauliX ((h,p) : Fin n × Fin m) ∧
    loadRect n m (sideSpin p h 2) = -skewY ((h,p) : Fin n × Fin m) := by
  have he := read_letters ((h,p) : Fin n × Fin m)
  simp only [atOne_op] at he
  have e (A) : loadRect n m A = emb _ (move (rect n m) A) := rfl
  simp only [e,sideSpin]
  simp only [rect_action]
  exact he

theorem rect_edge (ht : 0 ≤ t) (hk : 0 ≤ K) (v : Wave (Fin n × Fin m))
    (p q : Fin m) (h l : Fin n) :
    (ev v (loadRect n m (edge (coef t K) p q h l))).re =
      XY.Square.Bath.base (frame ht hk) v (h,p) (l,q) := by
  have e (p : Fin m) (h : Fin n) := rect_spin (n := n) (m := m) p h
  rw [edge,Fin.sum_univ_three]
  have mul (A B : Mat (Grid n m)) : loadRect n m (A * B) = loadRect n m A * loadRect n m B :=
    map_mul _ _ _
  simp only [map_add,rect_scale]
  simp only [mul]
  simp only [(e _ _).1,(e _ _).2.1,(e _ _).2.2,neg_mul,mul_neg,
    neg_neg,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,XY.Square.Bath.base,
    frame,XY.Square.Bath.obs,XY.Square.Bath.at_Z]
  simp only [coef,show (1:Axis) ≠ 0 by decide,show (2:Axis) ≠ 0 by decide,ite_true,ite_false]
  unfold XY.Square.Bath.Probe.atSite
  ring

end SquareBand.Film
