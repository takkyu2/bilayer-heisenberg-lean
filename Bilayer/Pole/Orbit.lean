module

public import Bilayer.Pole.Odd
public import Bilayer.Dynamic.Mean

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000

/-- Real Fourier multiplier averaged over both signs and the exchange of axes. -/
def dihedral (r : Rung n) (x : Cell) : ℝ :=
  (cosC (r.1*(x.1 : Coord n)) * cosC (r.2*(x.2 : Coord n)) + cosC (r.1*(x.2 : Coord n)) * cosC (r.2*(x.1 : Coord n))) / 2

def orbit (x : Addr) (p : Mode n) : ℝ := tau p.2 x.2 * dihedral p.1 x.1

theorem orbit_flip (x : Addr) (p : Mode n) : orbit x (flipM p) = orbit x p := by
  simp only [orbit,dihedral,flipM,Prod.fst_swap,Prod.snd_swap]
  ring

theorem dihedral_sum (r : Rung n) (x : Cell) :
    ∑ f : Frame, charC r (wrap n (turnCell f x)) = 8 * (dihedral r x : ℂ) := by
  rcases x with ⟨a,b⟩
  simp [Frame,Fintype.sum_prod_type,turnCell,charC,wrap,mul_neg,
    unitC_add,unitC_neg]
  apply Complex.ext <;> simp [dihedral,cosC] <;> ring

theorem character_sum (p : Mode n) (x : Addr) :
    ∑ f : Frame, character p (orient f x) = 8 * orbit x p := by
  simp only [character,orient,← mul_sum,← Complex.re_sum,dihedral_sum]
  simp [orbit]
  ring

theorem placed_basis (p j : Mode n) (x : Addr) :
    basis p (place j x) = basis p j * (tau p.2 x.2 : ℂ) * charC p.1 (wrap n x.1) := by
  have ht : tau p.2 (j.2 ^^ x.2) = tau p.2 j.2 * tau p.2 x.2 := by
    rcases p with ⟨_,_|_⟩ <;> rcases j with ⟨_,_|_⟩ <;> rcases x with ⟨_,_|_⟩ <;>
      norm_num [tau,sublatticeSign]
  simp only [basis,place,charC_add,ht,Complex.ofReal_mul]
  ring

theorem orbit_basis (p j : Mode n) (x : Addr) :
    (∑ f : Frame, basis p (place j (orient f x))) = 8 * (orbit x p : ℂ) * basis p j := by
  simp only [placed_basis,orient,← mul_sum,dihedral_sum,orbit,Complex.ofReal_mul]
  ring

theorem orbit_kernel (p i j : Mode n) (x : Addr) :
    (∑ f : Frame, kernel p i (place j (orient f x))) = 8 * orbit x p * kernel p i j := by
  simp only [kernel,ar,ai,sum_add_distrib,← mul_sum,← Complex.re_sum,← Complex.im_sum,orbit_basis]
  simp
  ring

end Bilayer.Pole
