module

public import Bilayer.Block.Transpositions

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Nonnegative local forms as inequalities in the correlation labels -/

theorem lin_val (hn : 12 < side n) {u : Wave (box n g)} (hu : mass u = 1)
    {i j k l : Addr} (hi : Near i) (hj : Near j) (hk : Near k) (hl : Near l) :
    Lin.val u (lin (i,j,k,l)) =
      𝔼 p : Pose n, 4 * weight u (view p i,view p j,view p k,view p l) := by
  have h (p : Pose n) :
      4 * weight u (view p i,view p j,view p k,view p l) =
      if i=j then (if k=l then 4 else 2*(oneD u (view p k) (view p l)+1))
      else if k=l then 2*(oneD u (view p i) (view p j)+1)
      else twoD u (view p i) (view p j) (view p k) (view p l) +
        oneD u (view p i) (view p j) + oneD u (view p k) (view p l) + 1 := by
    refine (quadruple u hu _ _ _ _).trans ?_
    simp only [inj_site g hn hi hj,inj_site g hn hk hl]
  simp only [h,expect_if,←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  simp [lin,apply_ite (Lin.val u),hu,hn,S,F,add_assoc]

abbrev List4 (α : Type) := List (ℤ × Word4 α)

def render {α : Type} (a : α → Addr) (L : List4 α) : Lin :=
  L.flatMap fun t => Lin.mul t.1 (lin (remap a t.2))

def plan {α : Type} (r : α ≃ Site P) (L : List4 α) : Plan P :=
  L.map fun t => (t.1,exchange2 (remap r t.2))

structure Chart (α : Type) where
  atSite : α → Addr
  apart : Function.Injective atSite
  close : ∀ i, Near (atSite i)

variable {α : Type}

def Chart.lift (a : Chart α) (hn : 12 < side n) (g : ℝ)
    (r : α ≃ Site P) (p : Pose n) : Site P ↪ Site (box n g) where
  toFun i := view p (a.atSite (r.symm i))
  inj' := by
    intro i j h
    exact r.symm.injective (a.apart ((view_inj hn p (a.close _) (a.close _)).mp h))

theorem score_cons (v : Wave P) (z : ℤ) (e : Motion P) (l : Plan P) :
    score ((z,e)::l) v = z * prodR v (v ∘ pre e) + score l v := by
  simp only [score,realize,Matrix.add_mulVec,Matrix.smul_mulVec,motion_mul,add_right]
  rw [← prodR_scale,Complex.ofReal_intCast]

theorem lift_step (a : Chart α) (hn : 12 < side n) (u : Wave (box n g))
    (r : α ≃ Site P) (p : Pose n) (w : Word4 α) (z : ℤ) (l : List4 α) :
    score (embed (a.lift hn g r p) (plan r ((z,w)::l))) u =
      z * weight u (remap (view p ∘ a.atSite) w) + score (embed (a.lift hn g r p) (plan r l)) u := by
  change score ((z,(exchange2 (remap r w)).viaEmbedding _)::_) u = _
  rw [score_cons,exchange2_lift]
  have he : remap (a.lift hn g r p) (remap r w) = remap (view p ∘ a.atSite) w := by
    have he (i : α) : a.lift hn g r p (r i) = (view p ∘ a.atSite) i := by
      change view p (a.atSite (r.symm (r i))) = _
      rw [r.symm_apply_apply]
      rfl
    simp only [remap,he]
    rfl
  rw [he]
  rfl

theorem render_rule (a : Chart α) (hn : 12 < side n) {u : Wave (box n g)}
    (hu : mass u = 1) (r : α ≃ Site P) (L : List4 α) :
    Lin.val u (render a.atSite L) =
      𝔼 p, 4 * score (embed (a.lift hn g r p) (plan r L)) u := by
  induction L with
  | nil => simp [plan,render,embed,score,realize,prodR,pairing]
  | cons t l ih =>
    rcases t with ⟨z,i,j,k,m⟩
    change Lin.val u (Lin.mul z (lin _) ++ render a.atSite l) = _
    rw [Lin.val_append,Lin.val_mul,ih]
    simp only [remap,lin_val hn hu (a.close i) (a.close j) (a.close k) (a.close m),
      mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    rw [lift_step]
    simp only [remap]
    ring_nf
    rfl

theorem render_nonneg (a : Chart α) (hn : 12 < side n) {u : Wave (box n g)}
    (hu : mass u = 1) {r : α ≃ Site P} {L : List4 α} (hp : PositiveAtZero (realize (plan r L))) :
    0 ≤ Lin.val u (render a.atSite L) := by
  rw [render_rule a hn hu r]
  exact expect_nonneg fun p _ => mul_nonneg (by norm_num) (embed_nonneg _ hp _)

end Bilayer.Block
