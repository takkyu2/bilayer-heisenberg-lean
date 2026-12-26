module

public import Bilayer.Triplet.Intertwine
public import Bilayer.Phases

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-!
# The bilayer in Bell coordinates

The dimensionless path is the rung triplet count plus t times the
in-plane exchange. At t = 1/g this is the original Hamiltonian divided by
gJ with 3/4 per rung added. In particular the same normalization works
at side two.
-/

abbrev SpinVec (n : ℕ) := Amplitudes (Rung n)
abbrev BellVec (n : ℕ) := Poly (Rung n)

def inPlane (n : ℕ) : Op (Rung n) :=
  (cost n : ℂ) • ∑ i, ∑ a : Bool, edge i (i + lattice n a)

def countSpin (n : ℕ) : PhysicalOp (Rung n) := ∑ i, rung i
def planeSpin (n : ℕ) : PhysicalOp (Rung n) :=
  (cost n : ℂ) • ∑ i, ∑ a : Bool, plane i (i + lattice n a)

def path (n : ℕ) (t : ℝ) : PhysicalOp (Rung n) :=
  countSpin n + (t : ℂ) • planeSpin n

theorem site_ne (i : Rung n) (a : Bool) : i ≠ i + lattice n a :=
  fun h => lattice_ne_zero n a (add_left_cancel
    (show i + lattice n a = i + 0 by rw [add_zero]; exact h.symm))

theorem encode_count (u : SpinVec n) : encode (countSpin n u) = number (encode u) := by
  simp only [countSpin, LinearMap.sum_apply,map_sum,encode_rung,number_eq]

theorem encode_planeSpin (u : SpinVec n) : encode (planeSpin n u) = inPlane n (encode u) := by
  simp only [planeSpin,inPlane,LinearMap.smul_apply,LinearMap.sum_apply,map_sum,map_smul,
    encode_plane (site_ne _ _)]

theorem encode_path (u : SpinVec n) (t : ℝ) :
    encode (path n t u) = number (encode u) + (t:ℂ) • inPlane n (encode u) := by
  rw [path,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,encode_count,encode_planeSpin]

def through (u : SpinVec n) (σ : Bits (Rung n)) (v : Rung n) :=
  ∑ i : Rung n, u (σ ∘ Equiv.swap (i,false) (i+v,true))

theorem thread (u : SpinVec n) (σ : Bits (Rung n)) (v : Rung n) :
    (∑ i : Rung n, u (σ ∘ Equiv.swap (i,true) (i+v,false))) = through u σ (-v) := by
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun i => ?_
  simp only [Equiv.coe_addRight,add_neg_cancel_right, Equiv.swap_comm (i,true)]

theorem planeSpin_apply (u : SpinVec n) (σ : Bits (Rung n)) :
    planeSpin n u σ = (cost n : ℂ) * ((through u σ (ex n) + through u σ (-ex n) +
      through u σ (ey n) + through u σ (-ey n)) / 2 - Fintype.card (Rung n) * u σ) := by
  simp only [planeSpin, LinearMap.smul_apply, Pi.smul_apply,smul_eq_mul,LinearMap.sum_apply,
    Finset.sum_apply]
  rw [sum_comm]
  have h (v : Rung n) : (∑ i, plane i (i+v) u σ) =
      (2:ℂ)⁻¹ * (through u σ v + through u σ (-v) - Fintype.card (Rung n) * u σ) := by
    simp only [plane_apply, ← mul_sum,sum_sub_distrib,sum_add_distrib,thread,
      sum_const,card_univ,nsmul_eq_mul]
    rfl
  rw [Fintype.sum_bool,h,h]
  simp only [lattice, Bool.false_eq_true, ↓reduceIte]
  ring

theorem countSpin_apply (u : SpinVec n) (σ : Bits (Rung n)) :
    countSpin n u σ = (2:ℂ)⁻¹ * (Fintype.card (Rung n) * u σ + through u σ 0) := by
  simp only [countSpin,LinearMap.sum_apply,Finset.sum_apply,rung_apply,← mul_sum,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,through,add_zero]

theorem swap_choice {α : Type} (d e : DecidableEq α) (x y : α) :
    @Equiv.swap α d x y = @Equiv.swap α e x y := by rw [Subsingleton.elim d e]

theorem swapAction_eq (hg : 0 ≤ g) (u : SpinVec n) (σ : Bits (Rung n)) :
    swapAction (P := box n g) u σ =
      (g : ℂ) * through u σ 0 + (cost n : ℂ) * (through u σ (ex n) +
        through u σ (-ex n) + through u σ (ey n) + through u σ (-ey n)) := by
  have h (d : Fin 5) : (∑ i : Cells (box n g), u (σ ∘ exchange (box n g) i d)) =
      through u σ (-(show Rung n from q (box n g) (step (box n g) d))) := by
    simp only [exchange, through, sub_eq_add_neg]
    refine sum_congr rfl fun i _ => ?_
    congr 3
    exact swap_choice _ _ _ _
  unfold swapAction
  rw [sum_comm]
  conv_lhs => arg 2; ext d; rw [← mul_sum]; erw [h d]
  simp only [Fin.sum_univ_five, box_step_3, box_step_4,
    show (show Rung n from q (box n g) (step (box n g) 0)) = 0 from map_zero (wrap n),
    show (show Rung n from q (box n g) (step (box n g) 1)) = ex n from rfl,
    show (show Rung n from q (box n g) (step (box n g) 2)) = ey n from rfl,
    neg_zero,neg_neg,
    show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = cost n from rfl, show (box n g).w 2 = cost n from rfl,
    show (box n g).w 3 = cost n from rfl, show (box n g).w 4 = cost n from rfl]
  ring

def offset (n : ℕ) (t : ℝ) : ℝ := (1/2 - t * cost n) * Fintype.card (Rung n)

theorem path_apply (hg : 0 < g) (u : SpinVec n) (σ : Bits (Rung n)) :
    path n g⁻¹ u σ = (g⁻¹ : ℝ) / (2:ℂ) * swapAction (P := box n g) u σ +
      (offset n g⁻¹ : ℂ) * u σ := by
  rw [path, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul,countSpin_apply,planeSpin_apply,swapAction_eq hg.le, offset]
  push_cast
  have h : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp
  ring

end Bilayer.Triplet
