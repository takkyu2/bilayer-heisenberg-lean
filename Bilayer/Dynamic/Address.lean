module

public import Bilayer.Dynamic.Inversion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Addresses relative to a root

The Boolean records a change of sublattice. All five steps toggle it.
It equals the change of physical layer plus the parity of the displacement. -/

abbrev Addr := Cell × Bool

def home : Addr := (0,false)
def vertical : Addr := (0,true)
def east : Addr := ((1,0),true)
def west : Addr := ((-1,0),true)
def north : Addr := ((0,1),true)
def south : Addr := ((0,-1),true)

def join (x y : Addr) : Addr := (x.1+y.1,x.2 ^^ y.2)
def rev (x : Addr) : Addr := (-x.1,x.2)

def place (i : Mode n) (x : Addr) : Mode n :=
  (i.1 + wrap n x.1,i.2 ^^ x.2)

theorem join_assoc (x y z : Addr) : join (join x y) z = join x (join y z) := by
  simp [join,add_assoc]

theorem place_join (i : Mode n) (x y : Addr) :
    place i (join x y) = place (place i x) y := by
  simp [place,join,add_assoc]

@[simp] theorem place_home (i : Mode n) : place i home = i := by simp [place,home]

@[simp] theorem place_vertical (i : Mode n) : place i vertical = rung i := by
  simp [place,vertical,rung]

def radial (F : Addr → ℝ) : ℕ → Addr → ℝ
  | 0, x => F x
  | k+1, x => -(radial F k (join x east) + radial F k (join x north) +
      radial F k (join x west) + radial F k (join x south))

def filtered (F : Addr → ℝ) (k : ℕ) (b : Bool) : ℝ :=
  if b then -radial F k vertical else radial F k home

theorem kernel_plane (p i j : Mode n) :
    -(kernel p i (place j east) + kernel p i (place j north) +
      kernel p i (place j west) + kernel p i (place j south)) =
       (4*zeta p) * kernel p i j := by
  have h := kernel_hopR 0 p i j
  have h₀ := kernel_rung p i j
  have hw : (wrap n) (-1,0) = -ex n := by
    change wrap n (-(1,0)) = -wrap n (1,0)
    rw [map_neg]
  have hs : (wrap n) (0,-1) = -ey n := by
    change wrap n (-(0,1)) = -wrap n (0,1)
    rw [map_neg]
  rw [Fin.sum_univ_five] at h
  rcases j with ⟨r,_|_⟩ <;>
    simp [hop,nbr_disp,disp,place,east,west,north,south,rung,hw,hs,yVal,← sub_eq_add_neg,
      show wrap n (1,0) = ex n from rfl,show wrap n (0,1) = ey n from rfl] at h h₀ ⊢ <;>
    linarith only [h,h₀]

theorem kernel_radial (p i j : Mode n) (k : ℕ) (x : Addr) :
    radial (fun y => kernel p i (place j y)) k x = (4*zeta p)^k * kernel p i (place j x) := by
  induction k generalizing x with
  | zero => simp [radial]
  | succ k ih =>
    simp only [radial,ih,place_join,← mul_add,← mul_neg,kernel_plane,pow_succ,mul_assoc]

theorem kernel_filtered (p i j : Mode n) (k : ℕ) (b : Bool) :
    filtered (fun y => kernel p i (place j y)) k b =
      (4*zeta p)^k * (if b then parityM p else 1) * kernel p i j := by
  cases b <;> simp [filtered,kernel_radial,kernel_rung,mul_assoc]

end Bilayer.Dynamic
