module

public import Bilayer.Pole.Minor
public import Bilayer.Angular.Sharp.Cap

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000

/-- Three cells at and next to a reflection plane. The parallel coordinate
is already even under the transverse reflection. -/
def tile (s : Bool) (a b c : ℝ) : Beam :=
  ⟨3, s, ![(0,0), (0,1), (1,0)], ![a,b,c]⟩

def tip (s : Bool) (c : ℝ) : Beam :=
  ⟨1, s, ![(1,0)], ![c]⟩

theorem tile_fits (hn : 1 ≤ n) (s : Bool) (a b c : ℝ) :
    (tile s a b c).fits n 0 := by
  intro i
  change Fin 3 at i
  fin_cases i <;> simp [tile,hn]

theorem tip_fits (hn : 2 ≤ n) (s : Bool) (c : ℝ) :
    (tip s c).fits n 1 := by
  intro i
  change Fin 1 at i
  fin_cases i
  simpa [tip] using hn

def plane3 (a b c x y : ℝ) :=
  x*(a+b*y)^2 + 2*(2*x^2-1)*(a+b*y)*c + (4*x^3-3*x)*c^2

def angular3 (a b c z Y : ℝ) :=
  a^2*z + 2*a*b*(z^2-Y) + b^2*(z^3-z*Y) +
  2*a*c*(2*(z^2+Y)-1) + 2*b*c*(2*(z^3-z*Y)-z) +
  c^2*(4*(z^3+3*z*Y)-3*z)

theorem tile_quadratic (a b c x y : ℝ) :
    quadratic ![(0,0), (0,1), (1,0)] ![a,b,c] x y = plane3 a b c x y := by
  norm_num [quadratic,Fin.sum_univ_three,gram,harmonic,plane3]
  ring

theorem tile_raw (s : Bool) (a b c : ℝ) (p : Mode n) :
    (tile s a b c).weight p =
      if p.2 = s then plane3 a b c (parityM p * cosC p.1.1) (parityM p * cosC p.1.2) else 0 := by
  rw [← tile_quadratic]
  rfl

theorem tip_weight (s : Bool) (c : ℝ) (p : Mode n) :
    (tip s c).weight p = (tile s 0 0 c).weight p := by
  rw [tile_raw]
  change (if p.2 = s then quadratic ![(1,0)] ![c]
    (parityM p * cosC p.1.1) (parityM p * cosC p.1.2) else 0) = _
  split
  · norm_num [quadratic,gram,harmonic,plane3]
    ring
  · rfl

theorem angular3_mean (a b c x y : ℝ) :
    (plane3 a b c x y + plane3 a b c y x)/2 =
      angular3 a b c ((x+y)/2) (((x-y)/2)^2) := by
  unfold plane3 angular3
  ring

theorem tile_weight (s : Bool) (a b c : ℝ) (p : Mode n) :
    bothDirections (tile s a b c).weight p =
      if p.2 = s then angular3 a b c (zeta p) (Angular.weight p.1) else 0 := by
  simp only [bothDirections,tile_raw,flip_parity]
  by_cases hs : p.2 = s
  · simp only [hs,ite_true,flipM,Prod.fst_swap,
      Prod.snd_swap,angular3_mean]
    congr 1
    · unfold zeta gamma
      ring
    · rcases p with ⟨q,_|_⟩ <;>
        simp [Angular.weight,parityM,sublatticeSign]
      ring
  · simp [show (flipM p).2 = p.2 from rfl,hs]

end Bilayer.Pole
