module

public import Bilayer.Order.Laplacian
public import Bilayer.Order.Modes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Checkerboard modes and the two parts of the adjacency matrix -/

def rung (i : Mode n) := (i.1,!i.2)

theorem basis_rung (p i : Mode n) :
    basis p (rung i) = -(parityM p : ℂ) * basis p i := by
  rcases p with ⟨k,_|_⟩ <;> rcases i with ⟨r,_|_⟩ <;>
    simp [rung,basis,tau,parityM,sublatticeSign]

theorem charC_axis (k r d : Rung n) :
    charC k (r-d) + charC k (r+d) = (2 * (charC k d).re : ℝ) * charC k r := by
  rw [charC_sub,charC_add,← mul_add,add_comm (conj _),Complex.add_conj,mul_comm]

theorem nbr_zero (i : Site (box n g)) : nbr i 0 = rung i := by
  rcases i with ⟨r,_|_⟩ <;> simp [nbr,src,dst,incident,rung,
    show step (box n g) 0 = 0 from rfl] <;> rfl

def disp (n : ℕ) : Fin 5 → Rung n := ![0,ex n,ey n,-ex n,-ey n]

theorem box_disp (g : ℝ) (n : ℕ) (d : Fin 5) :
    q (box n g) (step (box n g) d) = disp n d := by
  fin_cases d
  · exact map_zero (wrap n)
  · rfl
  · rfl
  · exact box_step_3 _ _
  · exact box_step_4 _ _

theorem nbr_disp (g : ℝ) (i : Mode n) (d : Fin 5) :
    nbr (P:=box n g) i d =
      (if i.2 then i.1 + disp n d else i.1 - disp n d,!i.2) := by
  rcases i with ⟨r,_|_⟩
  · exact congrArg (fun t : Rung n => (r-t,true)) (box_disp g n d)
  · exact congrArg (fun t : Rung n => (r+t,false)) (box_disp g n d)

theorem nbr_all (g : ℝ) (i : Mode n) (f : Mode n → ℂ) :
    (∑ d, f (nbr (P:=box n g) i d)) = f (rung i) +
      (f (i.1-ex n,!i.2) + f (i.1+ex n,!i.2)) +
      (f (i.1-ey n,!i.2) + f (i.1+ey n,!i.2)) := by
  rw [Fin.sum_univ_five]
  rcases i with ⟨r,_|_⟩ <;>
    simp [nbr_disp,disp,rung,← sub_eq_add_neg] <;> abel

theorem basis_all (g : ℝ) (p i : Mode n) :
    (∑ d, basis p (nbr (P:=box n g) i d)) = -(yVal p : ℂ) * basis p i := by
  have h (d : Rung n) :
      basis p (i.1-d,!i.2) + basis p (i.1+d,!i.2) =
        (2 * (charC p.1 d).re : ℝ) * basis p (rung i) := by
    change (tau p.2 (!i.2) : ℂ) * charC p.1 (i.1 - d) +
      (tau p.2 (!i.2) : ℂ) * charC p.1 (i.1 + d) = _
    rw [← mul_add,charC_axis]
    exact mul_left_comm ..
  rw [nbr_all g i (basis p),h,h,basis_rung,charC_ex,charC_ey]
  simp only [yVal,zeta,gamma,cosC]
  push_cast
  ring

def EigenMode (p : Mode n) (f : Mode n → ℝ) :=
  (∀ i, f (rung i) = -parityM p * f i) ∧
  ∀ (g : ℝ) (i : Mode n), (∑ d, f (nbr (P:=box n g) i d)) = -yVal p * f i

theorem ar_eigen (p : Mode n) : EigenMode p (ar p) := by
  constructor
  · intro i; simp [ar,basis_rung]
  intro g i
  simp only [ar,← Complex.re_sum,basis_all]
  simp

theorem ai_eigen (p : Mode n) : EigenMode p (ai p) := by
  constructor
  · intro i; simp [ai,basis_rung]
  intro g i
  simp only [ai,← Complex.im_sum,basis_all]
  simp

theorem EigenMode.laplace (hn : 0 < n) (hg : 0 ≤ g) {p : Mode n} {f : Mode n → ℝ}
    (h : EigenMode p f) (i : Site (box n g)) :
    lap (P:=box n g) f i = lambda g p * f i := by
  have he := h.2 g i
  erw [Fin.sum_univ_five,nbr_zero (g:=g),h.1 i] at he
  erw [lap,Fin.sum_univ_five,nbr_zero,h.1 i]
  simp only [show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = 1 from ite_eq_right hn.ne',
    show (box n g).w 2 = 1 from ite_eq_right hn.ne',
    show (box n g).w 3 = 1 from ite_eq_right hn.ne',
    show (box n g).w 4 = 1 from ite_eq_right hn.ne',lambda]
  unfold yVal at he
  linarith


def dc (p : Mode n) (d : Fin 5) := (charC p.1 (disp n d)).re

theorem dc_eq (p : Mode n) : dc p =
    ![1,cosC p.1.1,cosC p.1.2,cosC p.1.1,cosC p.1.2] := by
  funext d
  fin_cases d <;> simp [dc,disp,charC_neg,cosC]

theorem charC_diff (k r d : Rung n) :
    charC k r * conj (charC k (r-d)) = charC k d := by
  rw [← charC_sub,sub_sub_cancel]

theorem basis_edge (p : Mode n) (e : Link (box n g)) :
    ar p (src e) * ar p (dst e) + ai p (src e) * ai p (dst e) = -parityM p * dc p e.2 := by
  have he : basis p (src e) * conj (basis p (dst e)) =
      ((-parityM p:ℝ) : ℂ) * charC p.1 (disp n e.2) := by
    change ((1:ℝ):ℂ) * charC p.1 e.1 *
      conj (((-parityM p:ℝ):ℂ) * charC p.1 (e.1 - q (box n g) (step (box n g) e.2))) = _
    erw [box_disp]
    erw [map_mul,Complex.conj_ofReal,Complex.ofReal_one,one_mul,mul_left_comm,charC_diff]
  simpa [ar,ai,dc] using congrArg Complex.re he

theorem basis_edge_sq (p : Mode n) (e : Link (box n g)) :
    (ar p (src e)-ar p (dst e))^2 + (ai p (src e)-ai p (dst e))^2 =
      2 * (1 + parityM p * dc p e.2) := by
  linarith [basis_edge p e,basis_norm p (src e),basis_norm p (dst e)]

end Bilayer.Order
