module

public import Bilayer.Duplex.Words
public import XXZ.DotsMotion

/-! Motion for operators on both layers, adapted from Bilayer.Reduction.Motion. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Dots (Dye Stroke Tint wall diag flipX flipY plus flipX_sign diag_sign flipY_sign
  factor factor_sq)
open Dots.Dye
open Bilayer.Pole (Vertex)

variable (w : World)

def Motion (f : Cell → Cell) : Prop :=
  (∃ e : Equiv.Perm (Vertex w.L), move e w.ψ = w.ψ ∧ ∀ x, e (point w x) = point w (f x)) ∧
  (∃ s : ℝ, s*s = 1 ∧ ∀ x, tone (f x) = s * tone x)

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

theorem liftXY {f k : Cell → Cell} (e : Equiv.Perm (Vertex w.L))
    (he : move e w.ψ = w.ψ)
    (hi : ∀ x, e (Layers.point w x) = Layers.point w (f x))
    (hc : ∀ u, e (switch w.L u) = switch w.L (e u))
    (s : ℝ) (hs : s*s = 1) (ha : ∀ x, stagger (f x) = s * stagger x)
    (hk : ∀ x l, k (join x l) = join (f x) l) : Motion w k := by
  refine ⟨⟨e,he,?_⟩,s,hs,?_⟩
  · intro u
    obtain ⟨x,l,rfl⟩ := cases_site u
    rw [hk]
    specialize hi x
    cases l <;> simp only [point,bottom,top,hc] <;> rw [hi]
  intro u
  obtain ⟨x,l,rfl⟩ := cases_site u
  rw [hk]
  cases l <;> simp [tone,ha]

theorem extend_switch {n : ℕ} (e : Equiv.Perm (Bilayer.Rung n)) (u) :
    extend e (switch n u) = switch n (extend e u) := rfl

theorem Motion.diagonal (w) : Motion w turn := by
  let e := Layers.diagonal w.L
  refine liftXY (f:=Dots.diag) (extend e) ?_
    (fun x => vertex_map _ _ _ _ rfl (diag_sign x).symm)
    (extend_switch e) 1 (one_mul _) (fun x => by rw [one_mul,diag_sign]) turn_join
  let d : Equiv.Perm (Fin 5) := (Equiv.swap 1 2).trans (Equiv.swap 3 4)
  apply w.spatial _ d (by decide)
  rintro ⟨a,b⟩ k
  fin_cases k <;> rfl

theorem Motion.reflect (w) : Motion w vertical := by
  refine liftXY (f:=flipY) (extend (reverseY _)) ?_
    (fun x => vertex_map _ _ _ _ ?_ (flipY_sign x).symm)
    (extend_switch _) 1 (one_mul _) (fun x => by rw [one_mul,flipY_sign]) vertical_join
  · apply w.spatial _ (Equiv.swap 2 4) (by decide)
    rintro ⟨a,b⟩ k
    have hs : (Equiv.swap (2 : Fin 5) 4 : Fin 5 → Fin 5) = ![0,1,4,3,2] := by
      funext i; fin_cases i <;> rfl
    rw [hs]
    fin_cases k <;> simp [reverseY,Bilayer.RP.displacement,Prod.ext_iff] <;> abel
  · simp [reverseY,flipY,Bilayer.wrap]

theorem Motion.horizontal (w) : Motion w flipX := by
  have he : flipX = turn ∘ vertical ∘ turn := by
    funext p
    obtain ⟨x,l,rfl⟩ := cases_site p
    simp only [Function.comp_apply,flip_join,turn_join,vertical_join]; rfl
  rw [he]
  exact (diagonal w).comp ((reflect w).comp (diagonal w))

theorem Motion.translate (w) (z) : Motion w (drift z) := by
  refine liftXY (f:=Dots.plus z) (turnAt z w.L) (w.at_cell z) (turnAt_point _ z) ?_
    (stagger z) (stagger_unit z) (stagger_add z) (drift_join z)
  intro u
  unfold turnAt
  dsimp only
  split <;> rfl

theorem Motion.interchange (w) : Motion w swap := by
  refine ⟨⟨switch w.L,w.swap_layers,?_⟩,-1,by norm_num,?_⟩
  · intro u
    obtain ⟨x,l,rfl⟩ := cases_site u
    cases l <;> simp [point,swap_join,switch,vertex,Bilayer.RP.flipSite,Bilayer.RP.flipPoint]
  intro u
  obtain ⟨x,l,rfl⟩ := cases_site u
  cases l <;> simp [tone]

theorem wall_move (w) : Motion w wall := by
  have he : wall = drift (-1,0) ∘ flipX := by
    funext p
    obtain ⟨x,l,rfl⟩ := cases_site p
    simp only [wall_join,Function.comp_apply,flip_join,drift_join]
    congr 1
    ext <;> simp [wall,flipX,sub_eq_add_neg]
  rw [he]
  exact (Motion.translate w (-1,0)).comp (Motion.horizontal w)

variable {g : ℝ} {x y : Cell}
structure Lift (w : World) (f : Cell → Cell) (e : Equiv.Perm (Vertex w.L)) (g : ℝ) : Prop where
  fixed : move e w.ψ = w.ψ
  image : ∀ x, e (point w x) = point w (f x)
  unit : g*g = 1
  gauge : ∀ x, tone (f x) = g * tone x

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

end XY.Square.Layers.Both
