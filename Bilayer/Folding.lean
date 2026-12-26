module

public import Bilayer.Reflection

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Spin.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset

abbrev Bits (ι : Type) := ι → Bool
abbrev Vector (ι : Type) := Bits ι → ℝ

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def bit (i : ι) (σ : Bits ι) : Bits ι := fun j => if j = i then !σ j else σ j

def sign (i : ι) (σ : Bits ι) : ℝ := if σ i then 1 else -1

def bilinear (u : Vector ι) (a : Bits ι → ℝ) (p : Bits ι → Bits ι) : ℝ :=
  ∑ σ, a σ * u σ * u (p σ)

def normSq (u : Vector ι) : ℝ := ∑ σ, u σ ^ 2

def z (u : Vector ι) (i : ι) : ℝ := bilinear u (sign i) id / 2

def spinPair (η : ℝ) (u : Vector ι) (i j : ι) : ℝ :=
  -(bilinear u (fun σ => sign i σ * sign j σ) id +
    bilinear u (fun _ => 1) (bit j ∘ bit i) +
    η * bilinear u (fun σ => sign i σ * sign j σ) (bit j ∘ bit i)) / 4

def cost (η pen : ℝ) (u : Vector ι) (i j : ι) (d : ℝ) : ℝ :=
  spinPair η u i j - d * (z u i - z u j) + (d ^ 2 / 2 + pen * |d|) * normSq u

def relabel (e : ι ≃ κ) (u : Vector ι) : Vector κ := fun σ => u (σ ∘ e)

omit [Fintype ι] [Fintype κ] in
theorem bit_map (e : ι ≃ κ) (i : ι) (σ : Bits κ) :
    bit (e i) σ ∘ e = bit i (σ ∘ e) := by
  funext x
  simp [bit, e.injective.eq_iff]

omit [Fintype ι] in
theorem bit_comm (i j : ι) : bit j ∘ bit i = bit i ∘ bit j := by
  funext σ x
  by_cases h : i = j
  · rw [h]
  by_cases hi : x = i
  · simp [bit, hi, h]
  by_cases hj : x = j
  · simp [bit, hj, Ne.symm h]
  simp [bit, hi, hj]

theorem normSq_relabel (e : ι ≃ κ) (u : Vector ι) :
    normSq (relabel e u) = normSq u :=
  Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun _ => rfl

theorem z_relabel (e : ι ≃ κ) (u : Vector ι) (i : ι) :
    z (relabel e u) (e i) = z u i := by
  unfold z bilinear
  congr 1
  exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun _ => rfl

theorem spinPair_relabel (η : ℝ) (e : ι ≃ κ) (u : Vector ι) (i j : ι) :
    spinPair η (relabel e u) (e i) (e j) = spinPair η u i j := by
  unfold spinPair bilinear
  have h (σ : Bits κ) :
      relabel e u (bit (e j) (bit (e i) σ)) = u (bit j (bit i (σ ∘ e))) := by
    unfold relabel; rw [bit_map, bit_map]
  congr 4
  · exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun _ => rfl
  · refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
    simp only [Function.comp_apply, h]
    rfl
  · refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
    simp only [Function.comp_apply, h]
    rfl

theorem spinPair_comm (η : ℝ) (u : Vector ι) (i j : ι) :
    spinPair η u i j = spinPair η u j i := by
  have h (σ : Bits ι) : sign i σ * sign j σ = sign j σ * sign i σ := mul_comm _ _
  simp only [spinPair, bit_comm i j, h]

theorem cost_relabel (η pen : ℝ) (e : ι ≃ κ) (u : Vector ι) (i j : ι) (d : ℝ) :
    cost η pen (relabel e u) (e i) (e j) d = cost η pen u i j d := by
  rw [cost, cost, spinPair_relabel, z_relabel, z_relabel, normSq_relabel]

theorem cost_reverse (η pen : ℝ) (u : Vector ι) (i j : ι) (d : ℝ) :
    cost η pen u j i (-d) = cost η pen u i j d := by
  rw [cost, cost, spinPair_comm η u j i, abs_neg]
  ring

@[simp] theorem cost_zero (η pen : ℝ) (u : Vector ι) (i j : ι) :
    cost η pen u i j 0 = spinPair η u i j := by simp [cost]

theorem normSq_nonneg (u : Vector ι) : 0 ≤ normSq u := by unfold normSq; positivity

theorem cost_continuous (η pen : ℝ) (i j : ι) (d : ℝ) :
    Continuous (fun u => cost η pen u i j d) := by
  unfold cost spinPair z bilinear normSq
  fun_prop

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Cut.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset Reflection Matrix

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

abbrev Block (α β : Type) := Matrix (Bits α) (Bits β) ℝ

def split (u : Vector (α ⊕ β)) : Block α β := of fun σ τ => u (Sum.elim σ τ)

def stack (X : Block α β) : Vector (α ⊕ β) := fun σ => X (σ ∘ Sum.inl) (σ ∘ Sum.inr)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
@[simp] theorem stack_split (u : Vector (α ⊕ β)) : stack (split u) = u := by
  funext σ
  have he : Sum.elim (σ ∘ Sum.inl) (σ ∘ Sum.inr) = σ := by
    funext i; cases i <;> rfl
  simp only [stack, split, of_apply, he]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
@[simp] theorem stack_apply (X : Block α β) (σ : Bits α) (τ : Bits β) :
    stack X (Sum.elim σ τ) = X σ τ := rfl

theorem split_sum (f : Bits (α ⊕ β) → ℝ) :
    ∑ σ, f σ = ∑ σ : Bits α, ∑ τ : Bits β, f (Sum.elim σ τ) := by
  rw [← Fintype.sum_prod_type' (fun σ τ => f (Sum.elim σ τ))]
  symm
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β Bool).symm _ _ fun _ => rfl

theorem normSq_stack (X : Block α β) : normSq (stack X) = Reflection.weight X := by
  rw [normSq, split_sum, weight_entries]
  rfl

omit [Fintype α] [Fintype β] in
theorem bit_inl (σ : Bits α) (τ : Bits β) (i : α) :
    bit (Sum.inl i) (Sum.elim σ τ) = Sum.elim (bit i σ) τ := by
  funext x; cases x <;> simp [bit]

omit [Fintype α] [Fintype β] in
theorem bit_inr (σ : Bits α) (τ : Bits β) (i : β) :
    bit (Sum.inr i) (Sum.elim σ τ) = Sum.elim σ (bit i τ) := by
  funext x; cases x <;> simp [bit]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem stack_transpose (X : Block α β) :
    relabel (Equiv.sumComm α β) (stack X) = stack Xᵀ := rfl

def halfValue (X : Block α β) (a : Bits α → ℝ) (f : Bits α → Bits α) : ℝ :=
  ∑ i, a i * ∑ j, X i j * X (f i) j

theorem halfValue_left (X : Block α β) (a : Bits α → ℝ) (f : Bits α → Bits α) :
    halfValue (left X) a f = halfValue X a f := by
  simp only [halfValue, keep_left]

theorem halfValue_right (X : Block α β) (a : Bits β → ℝ) (f : Bits β → Bits β) :
    halfValue (right X) a f = halfValue Xᵀ a f := by
  simp only [halfValue, keep_right, transpose_apply]

theorem z_inl (X : Block α β) (i : α) :
    z (stack X) (.inl i) = halfValue X (sign i) id / 2 := by
  rw [z, bilinear, split_sum]
  simp only [id_eq, sign, Sum.elim_inl, stack_apply, halfValue, Finset.mul_sum, mul_assoc]
  rfl

theorem z_inr (X : Block α β) (i : β) :
    z (stack X) (.inr i) = halfValue Xᵀ (sign i) id / 2 := by
  exact (z_relabel (Equiv.sumComm α β) (stack X) (.inr i)).symm.trans (z_inl Xᵀ i)

theorem pair_inl (η : ℝ) (X : Block α β) (i j : α) :
    spinPair η (stack X) (.inl i) (.inl j) =
      -(halfValue X (fun σ => sign i σ * sign j σ) id +
        halfValue X (fun _ => 1) (bit j ∘ bit i) +
        η * halfValue X (fun σ => sign i σ * sign j σ) (bit j ∘ bit i)) / 4 := by
  simp only [spinPair, bilinear, split_sum, halfValue, Function.comp_apply, id_eq, bit_inl,
    stack_apply, sign, Sum.elim_inl, Finset.mul_sum, mul_assoc]
  rfl

theorem cost_inl (η pen : ℝ) (X : Block α β) (i j : α) (d : ℝ) :
    cost η pen (stack (left X)) (.inl i) (.inl j) d =
      cost η pen (stack X) (.inl i) (.inl j) d := by
  simp only [cost, pair_inl, z_inl, halfValue_left, normSq_stack, weight_left]

theorem cost_inr (η pen : ℝ) (X : Block α β) (i j : β) (d : ℝ) :
    cost η pen (stack (right X)) (.inl i) (.inl j) d =
      cost η pen (stack X) (.inr i) (.inr j) d := by
  rw [← cost_relabel η pen (Equiv.sumComm α β) (stack X) (.inr i) (.inr j), stack_transpose]
  change _ = cost η pen (stack Xᵀ) (.inl i) (.inl j) d
  have he : Reflection.weight Xᵀ = Reflection.weight X := by
    simp only [weight_entries, transpose_apply]
    rw [sum_comm]
  simp only [cost, pair_inl, z_inl, halfValue_right, normSq_stack, weight_right, he]

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Crossing.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Reflection Matrix Finset

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def pOp (i : α) : Matrix (Bits α) (Bits α) ℝ := jump (sign i) id
def qOp (i : α) : Matrix (Bits α) (Bits α) ℝ := jump (fun _ => 1) (bit i)
def rOp (i : α) : Matrix (Bits α) (Bits α) ℝ := jump (sign i) (bit i)

theorem pair_split (η : ℝ) (X : Block α β) (i : α) (j : β) :
    spinPair η (stack X) (.inl i) (.inr j) =
      -(cross X (pOp i) (pOp j) + cross X (qOp i) (qOp j) +
          η * cross X (rOp i) (rOp j)) / 4 := by
  simp only [spinPair, bilinear, split_sum, id_eq, Function.comp_apply, bit_inl, bit_inr,
    stack_apply, sign, Sum.elim_inl, Sum.elim_inr, pOp, qOp, rOp, cross_jump, one_mul]
  rfl

theorem crossing_z (X : Block α β) (i : α) (j : β) (d : ℝ) :
    2 * (cross X (pOp i) (pOp j) +
        4 * d * (z (stack X) (.inl i) - z (stack X) (.inr j)) -
        2 * d ^ 2 * normSq (stack X)) ≤
      cross (left X) (pOp i) (pOp i) + cross (right X) (pOp j) (pOp j) := by
  have h := crossing X (sign i) (sign j) (2 * d)
  have hi : (∑ r, ∑ s, sign i r * X r s ^ 2) = 2 * z (stack X) (.inl i) := by
    rw [z_inl, halfValue, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [Finset.mul_sum, id_eq, sq]
  have hj : (∑ r, ∑ s, sign j s * X r s ^ 2) = 2 * z (stack X) (.inr j) := by
    rw [sum_comm, z_inr, halfValue, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [Finset.mul_sum, id_eq, sq, transpose_apply]
  rw [hi, hj] at h
  rw [normSq_stack]
  unfold pOp
  linarith

theorem crossing_cost {η : ℝ} (hη : 0 ≤ η)
    (X : Block α β) (i : α) (j : β) (d : ℝ) :
    spinPair η (stack (left X)) (.inl i) (.inr i) +
    spinPair η (stack (right X)) (.inl j) (.inr j) ≤
      2 * cost η 0 (stack X) (.inl i) (.inr j) d := by
  have hz := crossing_z X i j d
  have hq := reflection X (qOp i) (qOp j)
  have hr := mul_le_mul_of_nonneg_left (reflection X (rOp i) (rOp j)) hη
  rw [cost, pair_split, pair_split, pair_split, zero_mul, add_zero]
  linarith

theorem pair_right (η : ℝ) (X : Block α β) (i j : β) :
    spinPair η (stack (right X)) (.inr i) (.inr j) =
      spinPair η (stack X) (.inr i) (.inr j) := by
  have hs : (right X)ᵀ = right X := by
    ext a b
    simpa using (right_pos X).isHermitian.apply a b
  have he := spinPair_relabel η (Equiv.sumComm β β) (stack (right X)) (.inl i) (.inl j)
  rw [stack_transpose, hs] at he
  rw [show spinPair η (stack (right X)) (.inr i) (.inr j) =
    spinPair η (stack (right X)) (.inl i) (.inl j) from he]
  simpa only [cost_zero] using cost_inr η 0 X i j 0

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Fold.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Reflection Matrix Finset

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  w : E → ℝ
  nn : ∀ e, 0 ≤ w e

variable {V E H : Type}

def across (x y : H ⊕ H) : Prop :=
  x.isLeft ≠ y.isLeft

structure Cut (G : Graph V E) (H : Type) where
  splitSites : V ≃ H ⊕ H
  mirror : Equiv.Perm E
  invariant : ∀ e, G.w (mirror e) = G.w e
  mirror_src : ∀ e, splitSites (G.src (mirror e)) =
    Equiv.sumComm H H (splitSites (G.dst e))
  mirror_dst : ∀ e, splitSites (G.dst (mirror e)) =
    Equiv.sumComm H H (splitSites (G.src e))
  fixed : ∀ e, across (splitSites (G.src e)) (splitSites (G.dst e)) → mirror e = e

def folded (keepLeft : Bool) (x y : H ⊕ H) (d d' : ℝ) : ℝ :=
  if x.isLeft = y.isLeft then (if x.isLeft = keepLeft then d else -d') else 0

variable [Fintype H] [DecidableEq H]

theorem same_side (X : Block H H) (hX : X.IsHermitian) (η p : ℝ)
    (i j : H) (d : ℝ) :
    cost η p (stack X) (.inr i) (.inr j) d =
      cost η p (stack X) (.inl i) (.inl j) d := by
  have hs : Xᵀ = X := by
    ext a b
    simpa using hX.apply a b
  have he := cost_relabel η p (Equiv.sumComm H H) (stack X) (.inl i) (.inl j) d
  rw [stack_transpose, hs] at he
  exact he

theorem folded_pair (X : Block H H) {η p : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p)
    (x y : H ⊕ H) (d d' : ℝ)
    (hf : across x y → x = Equiv.sumComm H H y ∧ d' = d) :
    cost η p (stack (left X)) x y (folded true x y d d') +
      cost η p (stack (right X)) x y (folded false x y d d') ≤
    cost η p (stack X) x y d +
      cost η p (stack X) (Equiv.sumComm H H y) (Equiv.sumComm H H x) d' := by
  have hk (i : H) (b : ℝ) :
      spinPair η (stack (left X)) (.inl i) (.inr i) +
      spinPair η (stack (right X)) (.inl i) (.inr i) ≤
      2 * cost η p (stack X) (.inl i) (.inr i) b := by
    apply (crossing_cost hη X i i b).trans
    have h := mul_nonneg (mul_nonneg hp (abs_nonneg b)) (normSq_nonneg (stack X))
    unfold cost
    linarith
  rcases x with i | i <;> rcases y with j | j
  · change cost η p _ _ _ d + cost η p _ _ _ (-d') ≤
      _ + cost η p (stack X) (.inr j) (.inr i) d'
    rw [cost_inl, cost_inr, cost_reverse]
  · obtain ⟨he, hd⟩ := hf (by simp [across])
    subst d'
    change (Sum.inl i : H ⊕ H) = .inl j at he
    cases Sum.inl.inj he
    change cost η p _ _ _ 0 + cost η p _ _ _ 0 ≤ _ + cost η p (stack X) (.inl i) (.inr i) d
    rw [cost_zero, cost_zero, ← two_mul]
    exact hk i d
  · obtain ⟨he, hd⟩ := hf (by simp [across])
    subst d'
    change (Sum.inr i : H ⊕ H) = .inr j at he
    cases Sum.inr.inj he
    change cost η p _ _ _ 0 + cost η p _ _ _ 0 ≤ _ + cost η p (stack X) (.inr i) (.inl i) d
    rw [cost_zero, cost_zero, ← two_mul, spinPair_comm, spinPair_comm η (stack (right X))]
    have e := cost_reverse η p (stack X) (.inr i) (.inl i) d
    rw [← e]
    exact hk i (-d)
  · change cost η p _ _ _ (-d') + cost η p _ _ _ d ≤
      _ + cost η p (stack X) (.inl j) (.inl i) d'
    rw [same_side _ (left_pos X).isHermitian, same_side _ (right_pos X).isHermitian,
      cost_inl, cost_inr, cost_reverse, add_comm]

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Minimum.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset Matrix Reflection

variable {V E H : Type} [Fintype V] [DecidableEq V] [Fintype E]

def objective (G : Graph V E) (η : ℝ) (p : E → ℝ) (u : Vector V) (d : E → ℝ) : ℝ :=
  ∑ e, G.w e * cost η (p e) u (G.src e) (G.dst e) (d e)

def charge (d : E → ℝ) : ℝ := ∑ e, d e ^ 2

def Allowed (M : ℝ) (u : Vector V) (d : E → ℝ) : Prop :=
  normSq u = 1 ∧ ∀ e, |d e| ≤ M

def Best (G : Graph V E) (η M : ℝ) (p : E → ℝ) (u : Vector V) (d : E → ℝ) : Prop :=
  Allowed M u d ∧ ∀ v f, Allowed M v f →
    objective G η p u d ≤ objective G η p v f ∧
    (objective G η p v f = objective G η p u d → charge d ≤ charge f)

omit [Fintype E] in
theorem allowed_compact (M : ℝ) : IsCompact {x : Vector V × (E → ℝ) | Allowed M x.1 x.2} := by
  let A := {u : Vector V | normSq u = 1}
  let B := {d : E → ℝ | ∀ e, |d e| ≤ M}
  have ha : IsCompact A := by
    have hc : Continuous (normSq (ι := V)) := by unfold normSq; fun_prop
    apply (isCompact_univ_pi fun _ : Bits V => isCompact_closedBall (0:ℝ) 1).of_isClosed_subset
      (isClosed_eq hc continuous_const)
    intro u hu σ _
    have hh : u σ ^ 2 ≤ normSq u := single_le_sum (f := fun i => u i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ σ)
    change normSq u = 1 at hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hb : IsCompact B := by
    have he : B = Set.univ.pi (fun _ : E => Metric.closedBall (0:ℝ) M) := by
      ext d
      simp [B, Set.mem_pi, Metric.mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact ha.prod hb

theorem objective_continuous (G : Graph V E) (η : ℝ) (p : E → ℝ) :
    Continuous (fun x : Vector V × (E → ℝ) => objective G η p x.1 x.2) := by
  unfold objective cost spinPair bilinear normSq z bilinear
  fun_prop

theorem exists_best (G : Graph V E) (η : ℝ) (p : E → ℝ) {M : ℝ}
    {u : Vector V} {d : E → ℝ} (h : Allowed M u d) : ∃ v f, Best G η M p v f := by
  let F : Vector V × (E → ℝ) → ℝ := fun x => objective G η p x.1 x.2
  let K := {x : Vector V × (E → ℝ) | Allowed M x.1 x.2}
  have hc : IsCompact K := allowed_compact M
  have hf : Continuous F := objective_continuous G η p
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨(u,d), h⟩ hf.continuousOn
  have hk := hc.inter_right (isClosed_eq hf (continuous_const (y := F x)))
  have hg : Continuous (fun y : Vector V × (E → ℝ) => charge y.2) := by unfold charge; fun_prop
  obtain ⟨y, ⟨hy,he⟩, hq⟩ := hk.exists_isMinOn ⟨x,hx,rfl⟩ hg.continuousOn
  change F y = F x at he
  refine ⟨y.1,y.2,hy,fun v f h₁ => ?_⟩
  change F y ≤ F (v,f) ∧ (F (v,f) = F y → _)
  rw [he]
  exact ⟨hmin (show (v,f) ∈ K from h₁), fun h₂ => hq (show (v,f) ∈ _ from ⟨h₁,h₂⟩)⟩

namespace Cut

variable {G : Graph V E} [Fintype H] [DecidableEq H] (C : Cut G H)

def meets (e : E) : Prop := across (C.splitSites (G.src e)) (C.splitSites (G.dst e))

def field (d : E → ℝ) (b : Bool) (e : E) : ℝ :=
  folded b (C.splitSites (G.src e)) (C.splitSites (G.dst e)) (d e) (d (C.mirror e))

def block (u : Vector V) : Block H H := split (relabel C.splitSites u)

def copy (u : Vector V) (b : Bool) : Vector V :=
  relabel C.splitSites.symm (stack (if b then left (C.block u) else right (C.block u)))

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype H] [DecidableEq H] in
theorem restore (u : Vector V) :
    stack (C.block u) = relabel C.splitSites u := stack_split _

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem reblock (u : Vector V) (b : Bool) :
    relabel C.splitSites (C.copy u b) =
    stack (if b then left (C.block u) else right (C.block u)) := by
  funext σ
  have he : (σ ∘ C.splitSites) ∘ C.splitSites.symm = σ := by
    funext i
    simp
  simp only [copy, relabel, he]

omit [Fintype E] in
theorem allowed {M : ℝ} {u : Vector V} {d : E → ℝ} (h : Allowed M u d) (b : Bool) :
    Allowed M (C.copy u b) (C.field d b) := by
  constructor
  · have hs : Reflection.weight (C.block u) = 1 := by
      rw [← normSq_stack, C.restore, normSq_relabel, h.1]
    rw [copy, normSq_relabel, normSq_stack]
    cases b <;> simp [hs]
  · intro e
    unfold field folded
    split
    · split
      · exact h.2 _
      · rw [abs_neg]; exact h.2 _
    · rw [abs_zero]
      exact (abs_nonneg (d e)).trans (h.2 e)

end Cut

end Zigzag

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Zigzag/Erase.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Zigzag

open Finset

variable {V E H : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype H] [DecidableEq H] {G : Graph V E}

namespace Cut

variable (C : Cut G H) {η M : ℝ} {p : E → ℝ} {u : Vector V} {d : E → ℝ}

omit [Fintype E] in
theorem pair_compare (hη : 0 ≤ η) (hp : ∀ e, 0 ≤ p e)
    (hm : ∀ e, p (C.mirror e) = p e) (u : Vector V) (d : E → ℝ) (e : E) :
    cost η (p e) (C.copy u true) (G.src e) (G.dst e) (C.field d true e) +
      cost η (p e) (C.copy u false) (G.src e) (G.dst e) (C.field d false e) ≤
      cost η (p e) u (G.src e) (G.dst e) (d e) +
      cost η (p (C.mirror e)) u (G.src (C.mirror e)) (G.dst (C.mirror e)) (d (C.mirror e)) := by
  have he := folded_pair (C.block u) hη (hp e)
    (C.splitSites (G.src e)) (C.splitSites (G.dst e)) (d e) (d (C.mirror e))
    (fun hx => by rw [C.fixed e hx]; exact ⟨by simpa only [C.fixed e hx] using C.mirror_src e, rfl⟩)
  rw [← cost_relabel η _ C.splitSites (C.copy u true),
    ← cost_relabel η _ C.splitSites (C.copy u false),
    ← cost_relabel η _ C.splitSites u,
    ← cost_relabel η _ C.splitSites u (G.src (C.mirror e)),
    C.reblock, C.reblock, ← C.restore, C.mirror_src, C.mirror_dst, hm]
  exact he

theorem objective_compare (hη : 0 ≤ η) (hp : ∀ e, 0 ≤ p e)
    (hm : ∀ e, p (C.mirror e) = p e) (u : Vector V) (d : E → ℝ) :
    objective G η p (C.copy u true) (C.field d true) +
      objective G η p (C.copy u false) (C.field d false) ≤ 2 * objective G η p u d := by
  have h := sum_le_sum (s := univ) fun e _ =>
    mul_le_mul_of_nonneg_left (C.pair_compare hη hp hm u d e) (G.nn e)
  simp only [mul_add] at h
  have hr := Equiv.sum_comp C.mirror
    (fun e => G.w e * cost η (p e) u (G.src e) (G.dst e) (d e))
  simp only [C.invariant] at hr
  rw [sum_add_distrib, sum_add_distrib, hr] at h
  rw [two_mul]
  exact h

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
theorem charge_loss (d : E → ℝ) {e : E} (h : C.meets e) (hd : d e ≠ 0) :
    charge (C.field d true) + charge (C.field d false) < 2 * charge d := by
  have hall (i : E) : C.field d true i ^ 2 + C.field d false i ^ 2 ≤
      d i ^ 2 + d (C.mirror i) ^ 2 := by
    unfold field folded
    cases h₁ : (C.splitSites (G.src i)).isLeft <;>
      cases h₂ : (C.splitSites (G.dst i)).isLeft <;> simp [add_comm] <;> positivity
  have hlt : C.field d true e ^ 2 + C.field d false e ^ 2 <
      d e ^ 2 + d (C.mirror e) ^ 2 := by
    unfold meets across at h
    unfold field folded
    simp only [ite_eq_right h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg _)
  have hr := sum_lt_sum (s := univ) (fun i _ => hall i) ⟨e,mem_univ _,hlt⟩
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp C.mirror (fun i => d i ^ 2)] at hr
  rw [two_mul]; exact hr

theorem erase (hη : 0 ≤ η) (hp : ∀ e, 0 ≤ p e)
    (hm : ∀ e, p (C.mirror e) = p e) (hb : Best G η M p u d)
    {e : E} (hc : C.meets e) : d e = 0 := by
  have ha := hb.2 _ _ (C.allowed hb.1 true)
  have hb' := hb.2 _ _ (C.allowed hb.1 false)
  have he := C.objective_compare hη hp hm u d
  have h₁ := ha.2 (by linarith [ha.1, hb'.1])
  have h₂ := hb'.2 (by linarith [ha.1, hb'.1])
  by_contra hh
  linarith [C.charge_loss d hc hh]

end Cut


theorem domination (L : E → Type) [∀ e, Fintype (L e)] [∀ e, DecidableEq (L e)]
    (hc : ∀ e, ∃ C : Cut G (L e), C.meets e)
    (u : Vector V) (d : E → ℝ) (hu : normSq u = 1) :
    ∃ v, normSq v = 1 ∧ objective G 1 0 v 0 ≤ objective G 1 0 u d := by
  let M : ℝ := ∑ e, |d e|
  have ha : Allowed M u d := ⟨hu,fun e => single_le_sum
    (f := fun e => |d e|) (fun i _ => abs_nonneg _) (mem_univ e)⟩
  obtain ⟨v,f,hf⟩ := exists_best G 1 0 ha
  have he : f = 0 := by
    funext e
    obtain ⟨C, hi⟩ := hc e
    exact C.erase zero_le_one (fun _ => le_rfl) (fun _ => rfl) hf hi
  subst f
  exact ⟨v,hf.1.1,(hf.2 _ _ ha).1⟩

end Zigzag
end Bilayer
