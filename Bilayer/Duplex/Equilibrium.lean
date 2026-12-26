module

public import Bilayer.Duplex.Edges
public import Bilayer.Duplex.Rung
public import Bilayer.Duplex.Reflection

/-! Local stationarity in the real part. No derivative of the ground state is used. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Instrument Pulse.Axis Momentum
variable {w : World} {B : Dots.Tile}

theorem flat_ev (w : World) (A : Op (Vertex w.L)) :
    ev w.ψ (slope w A) = 0 := by
  have hh : (Bilayer.Pole.shifted w.u)ᴴ = Bilayer.Pole.shifted w.u := Bilayer.Pole.shifted_hermitian w.u
  have hk : Bilayer.Pole.shifted w.u *ᵥ w.ψ = 0 := Bilayer.Pole.shifted_kernel w.ground
  have he : ev w.ψ (Bilayer.Pole.shifted w.u * A) = 0 := by
    rw [← br_ev,← mulVec_mulVec,← hh,← br_adj,hk]
    simp [br]
  have ht : adOp (Bilayer.Pole.shifted w.u) A = adOp (Bilayer.Pole.operator w.L w.g) A := by
    rw [Bilayer.Pole.shifted,linear_ad,smul_ad,show adOp 1 A = 0 by simp [adOp],smul_zero,add_zero]
  rw [slope,← ht,ev_smul,adOp,ev_sub,he,← br_ev,← mulVec_mulVec,hk]
  simp [br]

theorem skew_ev {i j : Vertex w.L} (h : i ≠ j)
    (ha : (part w B .z)ᴴ = -part w B .z) :
    (ev w.ψ (halfAd i j (part w B .z))).re = field w B i j := by
  have ht := congrArg Complex.re (ev_adjoint w.ψ (pair i j * part w B .z))
  rw [conjTranspose_mul,ha,pair_adj h,neg_mul,ev_neg,Complex.neg_re,Complex.conj_re] at ht
  rw [field,halfAd,adOp,ev_smul,ev_sub,show (2:ℂ)⁻¹ = ((2⁻¹:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,Complex.sub_re]
  linarith only [ht]

def straight (e : Dots.Edge) : Dots.Tile := (0,[e.1,advance e.2 e.1])
def upright (p : Cell) : Dots.Tile := (0,[join p false,join p true])

def lateral (l : List Dots.Edge) (w : World) (B : Dots.Tile) :=
  Dots.total l fun e => full w (straight e) B
def transverse (r : List Cell) (w : World) (B : Dots.Tile) :=
  Dots.total r fun p => full w (upright p) B

theorem ev_total {α} (w : World) (l : List α) (f : α → Op (Vertex w.L)) :
    (ev w.ψ (Dots.total l f)).re = Dots.total l (fun i => (ev w.ψ (f i)).re) := by
  induction l with
  | nil => simp [Dots.total,Dots.empty_ev]
  | cons a l ih => rw [Dots.total_cons,Dots.total_cons,ev_add,Complex.add_re,ih]

theorem move_ne (w : World) (e : Dots.Edge) :
    point w e.1 ≠ point w (advance e.2 e.1) := by
  rw [adv]
  intro he
  have h := congrArg Prod.snd he
  simp [next] at h

theorem pillar_ne (w : World) (p : Cell) :
    point w (join p false) ≠ point w (join p true) := by
  simp [point,vertex]

theorem line_bound (r : List Cell) (ha : (part w B .z)ᴴ = -part w B .z) :
    |transverse r w B| ≤ (r.length:ℝ) * (2 * (width B:ℝ)) := by
  induction r with
  | nil => simp [transverse,Dots.total]
  | cons p r ih =>
    have h : |full w (upright p) B| ≤ 2 * (width B:ℝ) := by
      rw [upright,bond_column w _ _ (pillar_ne w p)]
      exact field_bound ha (pillar_ne w p)
    rw [transverse,Dots.total_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*_)]
    exact (abs_add_le ..).trans (add_le_add h ih)

theorem equilibrium {l : List Dots.Edge} {r : List Cell}
    (hf : Dots.Fit B) (ho : Dots.odd B)
    (hl : l.Nodup) (hc : covers B.2 l) (hr : r.Nodup) (hv : crosses B.2 r) :
    ∀ᶠ w in large, lateral l w B + w.g * transverse r w B = 0 ∧
      |transverse r w B| ≤ (r.length:ℝ) * (2 * (width B:ℝ)) := by
  have big : ∀ᶠ w in large, 0 < w.L :=
    (show Tendsto World.L large atTop from tendsto_comap).eventually (eventually_gt_atTop 0)
  filter_upwards [big,horizontal_sum (B:=B) hl hc .z,rung_sum (B:=B) hr hv .z,part_adjoint hf .z] with w hn h1 h2 ha
  rw [ite_eq_left ho] at ha
  refine ⟨?_,line_bound r ha⟩
  have hz := congrArg Complex.re (flat_ev w (part w B .z))
  rw [slope_eq hn,h1,h2,ev_add,Complex.add_re,ev_smul,Complex.re_ofReal_mul,
    ev_total,ev_total,Complex.zero_re] at hz
  refine Eq.trans ?_ hz
  unfold lateral transverse
  congr 1
  · apply Dots.total_eq
    intro e _
    rw [straight,bond_column w _ _ (move_ne w e)]
    exact (skew_ev (move_ne w e) ha).symm
  congr 1
  apply Dots.total_eq
  intro p _
  rw [upright,bond_column w _ _ (pillar_ne w p)]
  exact (skew_ev (pillar_ne w p) ha).symm


end XY.Square.Layers.Both
