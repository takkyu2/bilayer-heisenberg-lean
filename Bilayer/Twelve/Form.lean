module

public import Bilayer.Block.Render

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Twelve-spin patches, detached from the indexing of the full box -/

abbrev Pin := Fin 12
abbrev Bits := Pin → Bool
abbrev Mask4 := Word4 Pin
abbrev Hamilton := List4 Pin

def six : Period where
  G := ZMod 6
  projection := (Int.castAddHom (ZMod 6)).comp (AddMonoidHom.fst ℤ ℤ)
  onto := by
    intro x
    obtain ⟨i,h⟩ := ZMod.intCast_surjective x
    exact ⟨(i,0),h⟩
  mono := false
  w := 0
  nn := fun _ => le_rfl

def pins : Pin ≃ Site six := Fintype.equivOfCardEq (by
  change Fintype.card (Fin 12) = Fintype.card (ZMod 6 × Bool)
  rw [Fintype.card_prod,ZMod.card]; decide)

def count (x : Bits) : ℕ := ∑ i, (x i).toNat
def Middle (v : Bits → ℝ) := ∀ x, count x ≠ 6 → v x = 0

def turnBits (w : Mask4) (x : Bits) : Bits := x ∘ exchange2 w

def bilinear (w : Mask4) (v : Bits → ℝ) : ℝ :=
  ∑ x, v x * v (turnBits w x)

def form (L : Hamilton) (v : Bits → ℝ) :=
  (L.map fun t => (t.1:ℝ) * bilinear t.2 v).sum

@[simp] theorem form_nil (v : Bits → ℝ) : form [] v = 0 := rfl

theorem form_cons (z : ℤ) (w : Mask4) (l : Hamilton) (v : Bits → ℝ) :
    form ((z,w)::l) v = (z:ℝ)*bilinear w v + form l v := by simp [form]

theorem form_append (L K : Hamilton) (v : Bits → ℝ) :
    form (L++K) v = form L v + form K v := by simp [form]

def pinMap : Bits ≃ Config six := pins.arrowCongr (Equiv.refl Bool)

theorem neutral (x : Bits) : charge (pinMap x) = count x - (6:ℤ) := by
  unfold charge count
  have hc : Fintype.card (Cells six) = 6 := ZMod.card _
  rw [hc,← Equiv.sum_comp pins, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change (if x (pins.symm (pins i)) then (1:ℤ) else 0) = _
  rw [pins.symm_apply_apply]
  cases x i <;> rfl

theorem remap_swap {α β : Type} [DecidableEq α] [DecidableEq β]
    (r : α ≃ β) (i j k : α) : Equiv.swap (r i) (r j) (r k) = r (Equiv.swap i j k) := by
  simp [Equiv.swap_apply_def,apply_ite r]

theorem remap_ex {α β : Type} [DecidableEq α] [DecidableEq β] (r : α ≃ β)
    (w : Word4 α) (i : α) : exchange2 (remap r w) (r i) = r (exchange2 w i) := by
  simp only [exchange2,remap,Equiv.Perm.mul_apply,remap_swap]

theorem pin_turn (w : Mask4) (x : Bits) :
    pre (exchange2 (remap pins w)) (pinMap x) = pinMap (turnBits w x) := by
  ext i
  obtain ⟨j,rfl⟩ := pins.surjective i
  change x (pins.symm (exchange2 (remap pins w) (pins j))) =
    x (exchange2 w (pins.symm (pins j)))
  rw [remap_ex,pins.symm_apply_apply,pins.symm_apply_apply]

theorem score_form (L : Hamilton) (v : Wave six) :
    score (plan pins L) v = form L (fun x => (v (pinMap x)).re) +
      form L (fun x => (v (pinMap x)).im) := by
  induction L with
  | nil => simp [score,plan,realize,prodR,pairing]
  | cons t l ih =>
    rcases t with ⟨z,w⟩
    change score ((z,exchange2 (remap pins w))::plan pins l) v = _
    rw [score_cons,ih,form_cons,form_cons]
    have e : prodR v (v ∘ pre (exchange2 (remap pins w))) =
        bilinear w (fun x => (v (pinMap x)).re) +
        bilinear w (fun x => (v (pinMap x)).im) := by
      rw [prodR,pairing,Complex.re_sum,← Equiv.sum_comp pinMap,bilinear,bilinear,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by
        simp only [Function.comp_apply,pin_turn]
        simp [Complex.mul_re]
    rw [e]; ring

def MiddlePos (L : Hamilton) := ∀ v : Bits → ℝ, Middle v → 0 ≤ form L v

theorem middle_ok {L : Hamilton} (h : MiddlePos L) :
    PositiveAtZero (realize (plan pins L)) := by
  intro v hv
  have hz (x : Bits) (hc : count x ≠ 6) : v (pinMap x) = 0 :=
    hv _ (by rw [neutral]; omega)
  change 0 ≤ score (plan pins L) v
  rw [score_form]
  exact add_nonneg (h _ (fun x hx => by rw [hz x hx]; rfl))
    (h _ (fun x hx => by rw [hz x hx]; rfl))

end Bilayer.Block.Twelve
