module

public import Bilayer.Duplex.Physical
public import Bilayer.Layer.Quoted

/-! Sum the even prices from the certified two-dimensional charts and reuse the compressed odd prices. -/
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

open Bands.Ledger Bands.Factor Bands.Spins
open Bilayer.Layer (Fees input)
open Dots (Index)
variable {D : Index} {l r : Fees} {a b : Series} {n : ℕ}

def totalFees (w : World) (n : ℕ) (v : Fees) :=
  Dots.total v fun e => (e.2:ℝ) * (384*input w.u n e.1)

def Charged (D : Index) (n : ℕ) (v : Fees) (a : Series) :=
  Charges D a (fun w => totalFees w n v)

theorem Ticket.pay {i j} (h : Ticket D n i j a) (x : ℤ) :
    Charged D n [((i,j),x)] (mulPoly x a) := by
  filter_upwards [Charges.times h x] with w hw
  simpa only [totalFees,Dots.total_cons,Dots.total_nil,add_zero] using hw

theorem Charged.merge (hl : Charged D n l a) (hr : Charged D n r b) :
    Charged D n (l++r) (plusPoly a b) := by
  filter_upwards [Charges.add hl hr] with w hw
  rwa [totalFees,Dots.total_append]

def columnFees (C : Chart) (k i : ℕ) : Fees :=
  (List.range 26).flatMap fun j => if C k i j = 0 then [] else [((i,j),C k i j)]

def evenFees (C : Chart) (k : ℕ) : Fees :=
  (List.range 26).flatMap fun i => columnFees C k i

theorem even_fees (C : Chart) (k) (w : World) :
    totalFees w (2*k) (evenFees C k) = 384 * evenSum C (input w.u) k := by
  rw [totalFees,evenFees,Dots.total_flat,total_range,evenSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [columnFees,Dots.total_flat,total_range,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : C k i j = 0
  · simp [h,Dots.total]
  simp [h,Dots.total,mul_left_comm]

theorem book_value (w : World) (n) (z : Cell) (x : ℤ) (l : Fees) :
    totalFees w n (Bilayer.Layer.book z x l) =
      x * (384*input w.u n z) + totalFees w n l := by
  induction l with
  | nil => simp [totalFees,Bilayer.Layer.book,Dots.total]
  | cons t l ih =>
    obtain ⟨p,b⟩ := t
    rw [Bilayer.Layer.book]
    split
    · subst z
      simp only [totalFees,Dots.total_cons,Int.cast_add]
      ring
    unfold totalFees at ih
    simp only [totalFees,Dots.total_cons,ih]
    ring

theorem collect_value (w : World) (n) (P : Cell → ℤ) (v : List Cell) :
    totalFees w n (Bilayer.Layer.collect P v) =
      Dots.total v (fun z => (P z:ℝ) * (384*input w.u n (rep z))) := by
  induction v with
  | nil => simp [totalFees,Bilayer.Layer.collect,Dots.total]
  | cons z l ih => rw [Bilayer.Layer.collect,book_value,ih,Dots.total_cons]

theorem odd_fees (T : Chart) (s n) (w : World) (hn : 0 < w.L) :
    totalFees w n (Bilayer.Layer.collect (Spins.price T s) (cells n)) =
      384 * oddSum T (input w.u) s n := by
  rw [collect_value,cell_sum,oddSum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [(Bilayer.Layer.input_sym hn w.nonneg w.ground n).at_rep,mul_left_comm]

abbrev C0 := Ledger.Singlet.terms
abbrev T0 := unroll Ledger.Singlet.result.1
def scoreAt (w : World) := (Bands.Spins.scale:ℝ) * margin C0 T0 (input w.u)

def mergeSix (a b c d e f : Series) :=
  plusPoly (plusPoly (plusPoly a b) c) (plusPoly (plusPoly d e) f)

theorem integral {c d e f : Series}
    (ha : Charged D 0 (evenFees C0 0) a)
    (hb : Charged D 2 (evenFees C0 1) b)
    (hc : Charged D 4 (evenFees C0 2) c)
    (hd : Charged D 1 Bilayer.Layer.fees1 d)
    (he : Charged D 3 Bilayer.Layer.fees3 e)
    (hf : Charged D 5 Bilayer.Layer.fees5 f) :
    Charges D (mergeSix a b c d e f) scoreAt := by
  have hn : ∀ᶠ w in large, 0 < w.L :=
    (show Tendsto World.L large atTop from tendsto_comap).eventually (eventually_gt_atTop 0)
  filter_upwards [hn,Charges.add (Charges.add (Charges.add ha hb) hc)
    (Charges.add (Charges.add hd he) hf)] with w h hw
  have h1 := odd_fees T0 1 1 w h
  have h3 := odd_fees T0 2 3 w h
  have h5 := odd_fees T0 3 5 w h
  change totalFees w 1 (Bilayer.Layer.collect (Bilayer.Layer.cost 1) (cells 1)) = _ at h1
  rw [Bilayer.Layer.check1] at h1
  change totalFees w 3 (Bilayer.Layer.collect (Bilayer.Layer.cost 2) (cells 3)) = _ at h3
  rw [Bilayer.Layer.check3] at h3
  change totalFees w 5 (Bilayer.Layer.collect (Bilayer.Layer.cost 3) (cells 5)) = _ at h5
  rw [Bilayer.Layer.check5] at h5
  have h0 := even_fees C0 0 w
  have h2 := even_fees C0 1 w
  have h4 := even_fees C0 2 w
  norm_num only [Nat.reduceMul] at h0 h2 h4
  rw [h0,h2,h4,h1,h3,h5] at hw
  change Spent _ _ (mergeSix ..) _ at hw
  unfold scoreAt
  convert hw using 1
  rw [margin,evenPart,oddPart,Bands.Spins.scale,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,mul_assoc,
    mul_div_cancel₀ _ Ledger.unit_pos.ne']
  ring

end XY.Square.Layers.Both.Sheet
