module

public import Bilayer.Duplex.Inner

/-! Identification with the exact bilayer spectral normalization. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Sheet
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Instrument Pulse.Axis Momentum Bands
open Bands.Spins (Terms Hit)
variable {w : World}

open Dots (Index Report)
variable {D : Index} {l r : ℕ} {p : Cell} {u v : Column} {a : Series}

theorem true_wave (w : World) (p : Cell) (c : Dots.Dye) (k : ℕ) :
    wave w p c k =
      (Complex.I*2^k) • Layers.Sheet.col w.g (Layers.point w p) c k := by
  induction k with
  | zero => simp [wave,Layers.Sheet.col,ink,point,Layers.point]
  | succ k ih =>
    rw [wave,ih,slope,ad_smul]
    conv_rhs => rw [Layers.Sheet.col,Function.iterate_succ_apply']
    rw [pow_succ,← mul_assoc,mul_comm _ (2:ℂ),mul_smul (2:ℂ)]
    rfl

theorem physical_component (hu : ColumnFor l u) (hv : ColumnFor r v) (p) (c : Dots.Dye) :
    ∀ᶠ w in large, component w (right w 0 u) (right w p v) c =
      2^(l+r) * (4 * Bilayer.Dynamic.data w.u (Layers.point w 0) (Layers.point w p) (l+r)) := by
  filter_upwards [hu 0 c,hv p c] with w hx hy
  rw [component,right,right,← hx,← hy,true_wave,true_wave,← Layers.Sheet.full_chord w p c,
    conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ev_smul]
  have hh : star (Complex.I*2^l) * (Complex.I*2^r) = ((2^(l+r):ℝ):ℂ) := by
    change conj (Complex.I*2^l) * _ = _
    simp only [map_mul,map_pow,map_ofNat,Complex.conj_I]
    push_cast
    rw [pow_add,neg_mul,neg_mul,mul_mul_mul_comm,Complex.I_mul_I]
    ring
  rw [hh,Complex.re_ofReal_mul]
  rfl

def priceFactor (n i j : ℕ) : ℤ := (-1)^(i+j)*2^(5-n)

def Ticket (D : Index) (n i j : ℕ) (a : Series) :=
  Charges D a (fun w => 384*Bilayer.Layer.input w.u n (i,j))

theorem deliver (hu : ColumnFor l u) (hv : ColumnFor r v) {i j : ℕ}
    (h : Rectangle D (i,j) u v a) (hij : j ≤ i) (hl : l+r ≤ 5) :
    Ticket D (l+r) i j (mulPoly (priceFactor (l+r) i j) a) := by
  have hc := physical_component hu hv ((i:ℤ),(j:ℤ))
  have hr : rep ((i:ℤ),(j:ℤ)) = ((i:ℤ),(j:ℤ)) := by
    have hle : (j:ℤ) ≤ (i:ℤ) := by exact_mod_cast hij
    simp [rep,max_eq_left hle,min_eq_right hle]
  have hz : stagger ((i:ℤ),(j:ℤ)) = (-1:ℝ)^(i+j) := by
    change (-1:ℝ)^((i:ℤ)+(j:ℤ)) = _
    rw [← Nat.cast_add,zpow_natCast]
  filter_upwards [Charges.times h (priceFactor (l+r) i j),hc .x,hc .y,hc .z] with w hw hx hy hd
  have hp : (2:ℝ)^(5-(l+r))*2^(l+r) = 32 := by
    rw [← pow_add,Nat.sub_add_cancel hl]; norm_num
  have he : 384 * Bilayer.Layer.input w.u (l+r) (i,j) =
      (priceFactor (l+r) i j:ℝ) * square w (i,j) u v := by
    rw [Layers.input_eq,hr,hz,priceFactor,square,inner3,hx,hy,hd]
    push_cast
    linear_combination -12 * (-1:ℝ)^(i+j) *
      Bilayer.Dynamic.data w.u (Layers.point w 0) (Layers.point w ((i:ℤ),(j:ℤ))) (l+r) * hp
  rw [he]
  exact hw

end XY.Square.Layers.Both.Sheet
