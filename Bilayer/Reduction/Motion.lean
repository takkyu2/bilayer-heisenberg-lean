module

public import Bilayer.Reduction.Transport
public import Bilayer.Reduction.Words
public import XXZ.DotsMotion

/-! Spatial motions of a homogeneous string. The abstract operations on
cell coordinates and dyes are the ones used by XXZ.DotsMotion. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Dots (Dye Stroke Tint wall diag flipX flipY plus flipX_sign diag_sign flipY_sign
  factor factor_sq)
open Dots.Dye
open Bilayer.Pole (Vertex)

def diagonal (n : ℕ) : Equiv.Perm (Bilayer.Rung n) := Equiv.prodComm _ _

def reverseY (n : ℕ) : Equiv.Perm (Bilayer.Rung n) :=
  (Equiv.refl _).prodCongr (Equiv.neg _)

theorem vertex_map (n : ℕ) (x y : Cell) (e : Equiv.Perm (Bilayer.Rung n))
    (hp : e (Bilayer.wrap n x) = Bilayer.wrap n y) (hc : stagger x = stagger y) :
    extend e (vertex n x) = vertex n y := by
  refine Prod.ext hp ?_
  change Bilayer.shade (Bilayer.wrap n x) = Bilayer.shade (Bilayer.wrap n y)
  obtain ⟨w,rfl,_⟩ := realized n (g:=0) le_rfl
  rw [← paint w,← paint w] at hc
  change Bilayer.sublatticeSign (Bilayer.shade (Bilayer.wrap w.L x)) =
    Bilayer.sublatticeSign (Bilayer.shade (Bilayer.wrap w.L y)) at hc
  cases h : Bilayer.shade (Bilayer.wrap w.L x) <;>
    cases h' : Bilayer.shade (Bilayer.wrap w.L y) <;>
    first | rfl | norm_num [h,h',Bilayer.sublatticeSign] at hc

variable (w : World)

def Motion (f : Cell → Cell) : Prop :=
  (∃ e : Equiv.Perm (Vertex w.L), move e w.ψ = w.ψ ∧ ∀ x, e (point w x) = point w (f x)) ∧
  (∃ s : ℝ, s*s = 1 ∧ ∀ x, stagger (f x) = s * stagger x)

variable {w} {f k : Cell → Cell}

theorem Motion.comp (ha : Motion w f) (hb : Motion w k) : Motion w (f ∘ k) := by
  obtain ⟨⟨e,he,he'⟩,s,hs,hs'⟩ := ha
  obtain ⟨⟨u,hu,hu'⟩,r,hr,hr'⟩ := hb
  refine ⟨⟨u.trans e,?_,fun x => by rw [Equiv.trans_apply,hu',he']; rfl⟩,
    s*r,by rw [mul_mul_mul_comm,hs,hr,one_mul],fun x => by rw [Function.comp_apply,hs',hr',mul_assoc]⟩
  change move e (move u w.ψ) = _
  rw [hu,he]

theorem Motion.id (w) : Motion w _root_.id :=
  ⟨⟨Equiv.refl _,rfl,fun _ => rfl⟩,1,one_mul _,fun _ => (one_mul _).symm⟩

theorem Motion.diagonal (w) : Motion w diag := by
  refine ⟨⟨extend (Layers.diagonal _),?_,fun x => vertex_map _ _ _ _ rfl (diag_sign x).symm⟩,
    1,one_mul _,fun x => by rw [one_mul,diag_sign]⟩
  let d : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
  apply w.spatial _ d (by decide)
  rintro ⟨a,b⟩ k
  fin_cases k <;> rfl

theorem Motion.vertical (w) : Motion w flipY := by
  refine ⟨⟨extend (reverseY _),?_,fun x => vertex_map _ _ _ _ ?_ (flipY_sign x).symm⟩,
    1,one_mul _,fun x => by rw [one_mul,flipY_sign]⟩
  · apply w.spatial _ (Equiv.swap 2 4) (by decide)
    rintro ⟨a,b⟩ k
    have hs : (Equiv.swap (2 : Fin 5) 4 : Fin 5 → Fin 5) = ![0,1,4,3,2] := by
      funext i; fin_cases i <;> rfl
    rw [hs]
    fin_cases k <;> simp [reverseY,Bilayer.RP.displacement,Prod.ext_iff] <;> abel
  · simp [reverseY,flipY,Bilayer.wrap]

theorem Motion.horizontal (w) : Motion w flipX :=
  (diagonal w).comp ((vertical w).comp (diagonal w))

theorem Motion.translate (w) (z) : Motion w (plus z) :=
  ⟨⟨turnAt z w.L,w.at_cell z,turnAt_point _ z⟩,
    stagger z,stagger_unit z,stagger_add z⟩

theorem wall_move (w) : Motion w wall := by
  rw [show wall = plus (-1,0) ∘ flipX by funext x; ext <;> simp [wall,plus,flipX,sub_eq_add_neg]]
  exact (Motion.translate w (-1,0)).comp (Motion.horizontal w)

variable {g : ℝ} {x y : Cell}
structure Lift (w : World) (f : Cell → Cell) (e : Equiv.Perm (Vertex w.L)) (g : ℝ) : Prop where
  fixed : move e w.ψ = w.ψ
  image : ∀ x, e (point w x) = point w (f x)
  unit : g*g = 1
  gauge : ∀ x, stagger (f x) = g * stagger x

theorem Motion.lift (h : Motion w f) : ∃ e g, Lift w f e g := by
  obtain ⟨⟨e,he,hi⟩,g,hg,hg'⟩ := h
  exact ⟨e,g,he,hi,hg,hg'⟩

variable {e : Equiv.Perm (Vertex w.L)}

theorem Lift.ink_move (h : Lift w f e g) (x a) :
    MovesOp e (ink w x a) (factor g (a != z) • ink w (f x) a) := by
  have he (b) : MovesOp e (ladder (point w x) b) (ladder (point w (f x)) b) := by
    simpa [h.image] using MovesOp.word e [(point w x,b)]
  have hc : (g:ℂ) * color w.L (point w (f x)) = color w.L (point w x) := by
    rw [← Complex.ofReal_mul,paint,paint,h.gauge,← mul_assoc g,h.unit,one_mul]
  cases a
  · simp only [ink,spin,sx,factor,show (Dye.x != z) = true from rfl,ite_true,smul_smul,hc]
    exact .smul _ ((he _).add (he _))
  · change MovesOp e _ ((g:ℂ) • (Complex.I • ((color w.L (point w (f x)) : ℂ) • sy (point w (f x)))))
    rw [smul_comm (g:ℂ),smul_smul (g:ℂ),hc]
    exact .smul _ (.smul _ ((he _).sub (he _)))
  · rw [show factor g (Dye.z != z) = 1 from rfl,one_smul]
    exact ((he _).mul (he _)).sub ((he _).mul (he _))

theorem Lift.run_move (h : Lift w f e g) (u : Stroke Cell) :
    MovesOp e (run w u) (factor g (Dots.charge (u.map Prod.snd)) •
      run w (u.map (Prod.map f id))) := by
  induction u with
  | nil => simp only [List.map_nil,Dots.charge,run,factor,Bool.false_eq_true,ite_false,one_smul]; exact .one e
  | cons k u ih =>
    have hm := (h.ink_move k.1 k.2).mul ih
    have hf : factor g (k.2 != z) * factor g (Dots.charge (u.map Prod.snd)) =
        factor g (Dots.charge (k.2::u.map Prod.snd)) := by
      cases k.2 <;> cases hq : Dots.charge (u.map Prod.snd) <;>
        simp [Dots.charge,hq,factor,← Complex.ofReal_mul,h.unit]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hf] at hm
    exact hm

theorem Lift.link_move (h : Lift w f e g) (x y) :
    MovesOp e (link w x y) (link w (f x) (f y)) := by
  have hu (a) : MovesOp e (ink w x a * ink w y a) (ink w (f x) a * ink w (f y) a) := by
    have hh := (h.ink_move x a).mul (h.ink_move y a)
    rwa [Matrix.smul_mul,Matrix.mul_smul,smul_smul,factor_sq h.unit,one_smul] at hh
  exact ((hu Dye.x).add (hu Dye.y)).add (hu z)

theorem Motion.link_ev (h : Motion w f) (x y) :
    ev w.ψ (link w (f x) (f y)) = ev w.ψ (link w x y) := by
  obtain ⟨e,g,hh⟩ := h.lift
  simpa only [hh.fixed] using (hh.link_move x y).expectation w.ψ

end XY.Square.Layers
