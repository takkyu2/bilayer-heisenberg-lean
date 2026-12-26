module

public import Bilayer.Resolvent
public import Bilayer.Localization
public import Bilayer.Contact

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

open RP Zigzag

/-! # The common planar field and its staggered divergence -/

def flat (P : Period) (f : Cells P → ℝ) (i : Site P) : ℝ := f i.1
def alt (P : Period) (f : Cells P → ℝ) (i : Site P) : ℝ := if i.2 then -f i.1 else f i.1

def posDir (a : Bool) : Fin 5 := if a then 4 else 3
def negDir (a : Bool) : Fin 5 := if a then 2 else 1
def unit (a : Bool) : Cell := if a then (0,1) else (1,0)

def diff (t : Cells P) (h : Cells P → ℝ) (r : Cells P) := h r - h (r-t)
def drive (P : Period) (a : Bool) (h : Cells P → ℝ) (e : Link P) : ℝ :=
  if e.2 = posDir a then h e.1 else if e.2 = negDir a then -h (e.1-q P (unit a)) else 0

theorem mode_prod (a : Site P → ℝ) (v : Wave P) :
    prodR (diagonalSpin (mode a) v) v = 2 * ∑ i, a i * fieldMean v i := by
  rw [diag_expect]
  simp only [mode,sum_mul,fieldMean]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ σ, a i * spin (σ i) * ‖v σ‖^2) =
    2 * (a i * ((∑ σ, spin (σ i) * ‖v σ‖^2)/2))
  simp only [mul_assoc, ← mul_sum]
  ring

theorem alt_field (v : Wave P) (h : Cells P → ℝ) :
    (∑ i, alt P h i * fieldMean v i) =
      ∑ r : Cells P, h r * (fieldMean v (r,false) - fieldMean v (r,true)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [Fintype.sum_bool,alt,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem steps (hn : 0 < n) (g : ℝ) (a : Bool) :
    let P := box n g
    P.w (posDir a) = 1 ∧ P.w (negDir a) = 1 ∧
    q P (step P (posDir a)) = - q P (unit a) ∧
    q P (step P (negDir a)) = q P (unit a) := by
  have hw : Bilayer.cost n = 1 := by simp [Bilayer.cost,hn.ne']
  cases a
  · exact ⟨hw,hw,box_step_3 _ _,rfl⟩
  · exact ⟨hw,hw,box_step_4 _ _,rfl⟩

theorem axis_total (P : Period) (a : Bool) (h : Cells P → ℝ)
    (f : Link P → ℝ → ℝ) (h₀ : ∀ e, f e 0 = 0)
    (hw : P.w (posDir a) = 1 ∧ P.w (negDir a) = 1) :
    (∑ e, (graph P).w e * f e (drive P a h e)) =
      ∑ r, (f (r,posDir a) (h r) + f (r,negDir a) (-h (r-q P (unit a)))) := by
  rw [Fintype.sum_prod_type]
  rcases hw with ⟨hp,hm⟩
  refine sum_congr rfl fun r _ => ?_
  cases a <;> simp [graph, drive,Fin.sum_univ_five,posDir,negDir,h₀] at hp hm ⊢ <;>
    rw [hp,hm] <;> ring

theorem axis_price (hn : 0 < n) (a : Bool) (h : Cells (box n g) → ℝ) :
    price (P:=box n g) (drive _ a h) = ∑ r, h r ^ 2 := by
  let P := box n g
  let t := q P (unit a)
  obtain ⟨hp,hm,_⟩ := steps hn g a
  have he : (∑ r, h (r-t)^2) = ∑ r, h r ^ 2 :=
    Equiv.sum_comp (Equiv.subRight t) (fun r => h r ^ 2)
  rw [price,axis_total P a h (fun _ x => x^2/2) (by simp) ⟨hp,hm⟩]
  simp only [neg_sq,sum_add_distrib, ← sum_div]
  rw [he]
  ring

theorem axis_work (hn : 0 < n) (a : Bool) (h : Cells (box n g) → ℝ) :
    Drives (box n g) (drive _ a h) (alt _ (diff (q (box n g) (unit a)) h)) := by
  let P := box n g
  let t := q P (unit a)
  obtain ⟨hp,hm,hp',hm'⟩ := steps hn g a
  intro v
  rw [mode_prod,alt_field,work,axis_total P a h
    (fun e x => x * (fieldMean v ((graph P).src e) + fieldMean v ((graph P).dst e)))
    (by simp) ⟨hp,hm⟩]
  have he : (∑ r, h r * fieldMean v (r+t,true)) = ∑ r, h (r-t) * fieldMean v (r,true) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ fun r => by simp
  have he' : (∑ r, h (r-t) * fieldMean v (r-t,true)) = ∑ r, h r * fieldMean v (r,true) :=
    Equiv.sum_comp (Equiv.subRight t) (fun r => h r * fieldMean v (r,true))
  simp only [graph,P,hp',hm',sub_neg_eq_add, diff,neg_mul,mul_add,sub_mul,mul_sub,
    sum_add_distrib,sum_neg_distrib,sum_sub_distrib]
  rw [he,he']
  ring


theorem alt_abs (P : Period) (f : Cells P → ℝ) :
    ∑ i, |alt P f i| = 2 * ∑ r, |f r| := by
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun r _ => by simp [alt,two_mul]

theorem flat_abs (P : Period) (f : Cells P → ℝ) :
    ∑ i, |flat P f i| = 2 * ∑ r, |f r| := by
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun r _ => by simp [flat,two_mul]

theorem alt_sq (P : Period) (f : Cells P → ℝ) :
    ∑ i, (alt P f i)^2 = 2 * ∑ r, (f r)^2 := by
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun r _ => by simp [alt,two_mul]

theorem diff_abs (t : Cells P) (h : Cells P → ℝ) :
    ∑ r, |diff t h r| ≤ 2 * ∑ r, |h r| := by
  have hr : (∑ r, |h (r-t)|) = ∑ r, |h r| :=
    Equiv.sum_comp (Equiv.subRight t) (fun r => |h r|)
  refine (sum_le_sum (s:=univ) fun r _ => abs_sub (h r) (h (r-t))).trans ?_
  rw [sum_add_distrib,hr,two_mul]

theorem alt_contact (D : Finset (Cells P)) (h x : Cells P → ℝ)
    (u : Wave P) (f : Config P → ℝ) (hf : Away P f D)
    (hh : Supported (alt P h) D) (hx : Supported (flat P x) D) :
    prodR (B (alt P h) (diagonalSpin f u)) (Z (flat P x) u) =
      4 * ∑ r, h r * x r * mark u f r := by
  rw [contact hf hh hx,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [alt,flat,mark,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
  ring

end Bilayer.Response
