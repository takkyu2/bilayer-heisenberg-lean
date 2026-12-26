module

public import Bilayer.Layer.Tile
public import Bilayer.Layer.Sound
public import Bilayer.Remesh.Singlet

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

def active (W : Screen) (I : Mode n → Rule) (q : Rung n) :=
  offPeak (W (angle q.1) (angle q.2)) (angle q.1) (angle q.2) (average I q)

theorem occupation {M : Moments} (W : Screen)
    (h : ∀ q, Sound M 1 (angle q.1) (angle q.2) (average I q)) :
    OnGrid (n+1) W M 1 (populate (active W I)) := by
  intro a b i j hi hj
  refine ⟨average I (tile n a i,tile n b j),?_,?_⟩
  · simpa only [angle_tile a hi,angle_tile b hj] using h (tile n a i,tile n b j)
  simp only [populate,active,angle_tile a hi,angle_tile b hj]

def charge (P : Program) (I : Mode n → Rule) :=
  𝔼 q : Rung n, XY.Square.Bands.readout (screen P (angle q.1) (angle q.2)) (average I q)

def atom (I : Mode n → Rule) := (average I 0 1) / (side n:ℝ)^2

theorem off_charge (P : Program) (I : Mode n → Rule) :
    area (n+1) (populate (active (screen P) I)) / (4*((n+1:ℕ):ℝ)^2) =
      charge P I - strength P * atom I := by
  have hc : (Fintype.card (Rung n):ℝ) = (side n:ℝ)^2 := by
    simp [Rung,Coord,ZMod.card,pow_two]
  have h : 4*((n+1:ℕ):ℝ)^2 = (side n:ℝ)^2 := by
    rw [side,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have h₀ : angle (0:Coord n) = 0 := (angle_zero _).mpr rfl
  rw [populate_area,h,charge,expect_eq_sum_div_card,card_univ,hc]
  simp only [active,offPeak_eq,angle_origin,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    Prod.fst_zero,Prod.snd_zero,h₀,sub_div,atom,strength,mul_div_assoc]

end Bilayer.Layer
