module

public import Bilayer.Dynamic.Mixed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The commutator with the whole Hamiltonian -/

open RP (Link)

def bond (e : Link P) := perm (src e) (dst e)
def touches (i : Site P) (e : Link P) := i = src e ∨ i = dst e

theorem touching (i : Site P) (e : Link P) :
    touches i e ↔ incident i e.2 = e := by
  rcases i with ⟨r,_|_⟩ <;> simp [touches,incident,src,dst,Prod.ext_iff,eq_sub_iff_add_eq]

theorem touching_sum {A : Type} [AddCommMonoid A] (i : Site P) (F : Link P → A) :
    (∑ e, if touches i e then F e else 0) = ∑ d, F (incident i d) := by
  simp only [touching,Fintype.sum_prod_type,incident,Prod.mk.injEq,and_true]
  rw [sum_comm]
  simp

theorem supported_sum {A : Type} [AddCommMonoid A] (i : Site P) (F : Link P → A)
    (h : ∀ e, ¬touches i e → F e = 0) :
    (∑ e, F e) = ∑ d, F (incident i d) := by
  rw [← touching_sum]
  refine sum_congr rfl fun e _ => ?_
  split
  · rfl
  next he => exact h _ he

theorem end_link (i : Site P) (d : Fin 5) :
    bond (incident i d) = perm i (nbr i d) := by
  rcases i with ⟨r,_|_⟩
  · rfl
  · simp [bond,incident,nbr,src,dst,perm_comm (r,true)]

theorem touches_incident (i j : Site P) (d : Fin 5) :
    touches i (incident j d) ↔ i=j ∨ i=nbr j d := by
  rcases j with ⟨r,_|_⟩ <;> simp [touches,incident,nbr,src,dst,or_comm]

theorem supported_two {A : Type} [AddCommMonoid A] {i j : Site P} (h : i ≠ j)
    (F : Link P → A) (hF : ∀ e, ¬touches i e → ¬touches j e → F e = 0) :
    (∑ e, F e) = ∑ d, (F (incident i d) +
      if i=nbr j d then 0 else F (incident j d)) := by
  have hj : (∑ e, if touches i e then 0 else F e) =
      ∑ d, if i=nbr j d then 0 else F (incident j d) := by
    rw [supported_sum j (fun e => if touches i e then 0 else F e)]
    · simp [touches_incident,h]
    intro e he
    split
    · rfl
    next t => exact hF e t he
  rw [sum_add_distrib,← hj,← touching_sum,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp

def deriv (A : Op P) : Op P :=
  ∑ e : Link P, (P.w e.2 : ℂ) • comm (bond e) A

theorem swap_total (v : Wave P) : swapAction v =
    ∑ e : Link P, (P.w e.2 : ℂ) • bond e v := by
  funext σ
  rw [swapAction,Fintype.sum_prod_type]
  simp only [Finset.sum_apply (M:=fun _ : Config P => ℂ),Pi.smul_apply,smul_eq_mul]
  rfl

theorem deriv_apply (A : Op P) (v : Wave P) :
    deriv A v = swapAction (A v) - A (swapAction v) := by
  simp only [deriv,swap_total,map_sum,map_smul,LinearMap.sum_apply,comm,
    LinearMap.smul_apply,LinearMap.sub_apply,mul_apply_eq_comp,smul_sub,sum_sub_distrib]

theorem double_L {u : Wave P} (hu : Ground P u) (A : Op P) :
    (2:ℂ) • L u (A u) = deriv A u := by
  have he : swapAction u = (energy P u:ℂ) • u := funext
    ((ground_minimizes hu).eigen (ground_bottom hu))
  rw [deriv_apply,he,map_smul]
  funext σ
  rw [L,Pi.smul_apply,smul_eq_mul,excitation_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem derive_X (i : Site P) :
    deriv (X i) = ∑ d, (P.w d : ℂ) • current i (nbr i d) := by
  unfold deriv
  rw [supported_sum i]
  · simp only [end_link,current_comm,comm]
    rfl
  intro e h
  have he := not_or.mp (show ¬(i = src e ∨ i = dst e) from h)
  rw [bond,comm,(quiet_X he.1 he.2).eq,sub_self,smul_zero]


def twig (i j k : Site P) := X k * scalar i j - X j * scalar i k

def ownOrTwig (i j k : Site P) :=
  if k=i then X i - X j + (X i-X j) else twig i j k

theorem derive_current {i j : Site P} (h : i ≠ j) :
    deriv (current i j) =
      ∑ d, (P.w d : ℂ) • (ownOrTwig i j (nbr j d) -
        if nbr i d = j then 0 else twig j i (nbr i d)) := by
  unfold deriv
  rw [supported_two h.symm]
  · refine sum_congr rfl fun d _ => ?_
    have he : comm (perm j (nbr j d)) (current i j) = ownOrTwig i j (nbr j d) := by
      rw [ownOrTwig]
      split
      next e => rw [e,perm_comm,comm_own]
      next e => exact comm_path h (Ne.symm e) (nbr_ne _ _)
    simp only [end_link,he,smul_sub]
    change (P.w d : ℂ) • _ + (if j = nbr i d then 0 else (P.w d : ℂ) • _) = _
    by_cases e : nbr i d = j
    · rw [ite_eq_left e.symm,ite_eq_left e,smul_zero,add_zero,sub_zero]
    rw [ite_eq_right e,ite_eq_right (Ne.symm e),current_swap i j,comm_negative,
      comm_path h.symm (Ne.symm e) (nbr_ne _ _),smul_neg]
    rfl
  intro e hj hi
  have a := not_or.mp (show ¬(i = src e ∨ i = dst e) from hi)
  have b := not_or.mp (show ¬(j = src e ∨ j = dst e) from hj)
  rw [bond,comm_quiet h a.1 a.2 b.1 b.2,smul_zero]

end Bilayer.Dynamic
