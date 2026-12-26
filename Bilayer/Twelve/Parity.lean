module

public import Bilayer.Twelve.Form

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Sum and difference under one involution -/

def wSign (b : Bool) : ℝ := if b then -1 else 1

def project (a : Bits → Bits) (b : Bool) (v : Bits → ℝ) (x : Bits) :=
  v x + wSign b * v (a x)

def SignRule (a : Bits → Bits) (b : Bool) (v : Bits → ℝ) :=
  ∀ x, v (a x) = wSign b * v x

theorem project_sign {a : Bits → Bits} (h : Function.Involutive a) (b : Bool)
    (v : Bits → ℝ) : SignRule a b (project a b v) := by
  intro x
  cases b <;> simp [project,wSign,h x]
  ring

theorem SignRule.keep {a c : Bits → Bits} {b : Bool} {v : Bits → ℝ}
    (h : SignRule a b v) (hc : Function.Commute c a) (d : Bool) :
    SignRule a b (project c d v) := by
  intro x
  unfold project
  rw [hc x,h,h]; ring

theorem Middle.project {a : Bits → Bits} {v : Bits → ℝ} (h : Middle v)
    (ha : ∀ x, count x ≠ 6 → count (a x) ≠ 6) (b : Bool) :
    Middle (Twelve.project a b v) := by
  intro x hx
  simp [Twelve.project,h x hx,h (a x) (ha x hx)]

theorem project_sum (L : Hamilton) (a : Bits → Bits) (v : Bits → ℝ) :
    form L (project a false v) + form L (project a true v) =
      2 * (form L v + form L (v ∘ a)) := by
  have hh (w : Mask4) : bilinear w (project a false v) + bilinear w (project a true v) =
      2 * (bilinear w v + bilinear w (v ∘ a)) := by
    simp only [bilinear,← sum_add_distrib,mul_sum,Function.comp_apply]
    exact sum_congr rfl fun x _ => by simp [project,wSign]; ring
  induction L with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨z,w⟩
    simp only [form_cons]
    linear_combination (z:ℝ) * hh w + ih

def complement (x : Bits) : Bits := fun i => !x i

theorem complement_twice : Function.Involutive complement := by
  intro x; ext i; simp [complement]

theorem complement_middle (x : Bits) (h : count x ≠ 6) : count (complement x) ≠ 6 := by
  have hh : count (complement x) + count x = 12 := by
    unfold count
    rw [← sum_add_distrib]
    have e (i : Pin) : (complement x i).toNat + (x i).toNat = 1 := by
      simp only [complement]; cases x i <;> rfl
    simp [e,Pin]
  omega

theorem complement_form (L : Hamilton) (v : Bits → ℝ) :
    form L (v ∘ complement) = form L v := by
  have hh (w : Mask4) : bilinear w (v ∘ complement) = bilinear w v :=
    Fintype.sum_equiv (complement_twice.toPerm) _ _ fun _ => rfl
  simp only [form,hh]

def moveBits (r : Equiv.Perm Pin) : Equiv.Perm Bits := r.arrowCongr (Equiv.refl _)

theorem move_middle (r : Equiv.Perm Pin) (x : Bits) (h : count x ≠ 6) :
    count (moveBits r x) ≠ 6 := by
  have he : count (moveBits r x) = count x :=
    Equiv.sum_comp r.symm (fun i => (x i).toNat)
  exact he ▸ h

def rename (r : Equiv.Perm Pin) (L : Hamilton) : Hamilton :=
  L.map fun t => (t.1,remap r t.2)

theorem moved (r : Equiv.Perm Pin) (L : Hamilton) (v : Bits → ℝ) :
    form L (v ∘ moveBits r) = form (rename r L) v := by
  have he (w : Mask4) (x : Bits) :
      moveBits r (turnBits w x) = turnBits (remap r w) (moveBits r x) := by
    ext i
    obtain ⟨j,rfl⟩ := r.surjective i
    change x (exchange2 w (r.symm (r j))) = x (r.symm (exchange2 (remap r w) (r j)))
    rw [remap_ex,r.symm_apply_apply,r.symm_apply_apply]
  have hh (w : Mask4) : bilinear w (v ∘ moveBits r) = bilinear (remap r w) v := by
    refine Fintype.sum_equiv (moveBits r) _ _ fun x => ?_
    simp only [Function.comp_apply,he]
  simp only [form,hh]
  simp only [rename,List.map_map,Function.comp_def]

end Bilayer.Block.Twelve
