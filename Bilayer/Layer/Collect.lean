module

public import Bilayer.Layer.Form
public import Bilayer.Six.Upper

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

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

/-! Combine the signed prices on square orbits before the high-order
commutator expansion. The reduction uses symmetry of the actual state. -/

abbrev Fees := List (Cell × ℤ)

def chargeRows (F : Cell → Lin) (l : Fees) :=
  l.flatMap fun p => Lin.mul p.2 (F p.1)

def book (z : Cell) (a : ℤ) : Fees → Fees
  | [] => [(z,a)]
  | (w,b) :: l => if z = w then (w,a+b) :: l else (w,b) :: book z a l

def collect (P : Cell → ℤ) : List Cell → Fees
  | [] => []
  | z :: l => book (rep z) (P z) (collect P l)

theorem book_val (F : Cell → Lin) (l : Fees) (z : Cell) (a : ℤ) :
    Six.val u (chargeRows F (book z a l)) =
      a * Six.val u (F z) + Six.val u (chargeRows F l) := by
  induction l with
  | nil => simp [book,chargeRows,Six.val_mul]
  | cons p l ih =>
    obtain ⟨w,b⟩ := p
    rw [book]
    split
    · subst z
      simp only [chargeRows,List.flatMap_cons,Six.val_append,Six.val_mul,Int.cast_add]
      ring
    unfold chargeRows at ih
    simp only [chargeRows,List.flatMap_cons,Six.val_append,ih]
    ring

theorem collect_val (F : Cell → Lin) (P : Cell → ℤ) (l : List Cell) :
    Six.val u (chargeRows F (collect P l)) =
      XY.Square.Dots.total l (fun z => P z * Six.val u (F (rep z))) := by
  induction l with
  | nil => simp [collect,chargeRows,XY.Square.Dots.total]
  | cons z l ih =>
    rw [collect,book_val,ih]
    simp [XY.Square.Dots.total]

def orbitRows (F : Cell → Lin) (T : Chart) (s j : ℕ) :=
  chargeRows F (collect (price T s) (cells j))

theorem rep_disc {z : Cell} (h : z ∈ disc k) : rep z ∈ disc k := by
  simp only [mem_disc,rep,XY.Square.SwapTail.count] at h ⊢
  have hv (w : ℤ) : (|w|).natAbs = w.natAbs := by
    rcases abs_choice w with hw|hw
    · rw [hw]
    rw [hw,Int.natAbs_neg]
  rcases le_total |z.1| |z.2| with h'|h'
  · rw [max_eq_right h',min_eq_left h',hv,hv,add_comm]
    exact h
  rw [max_eq_left h',min_eq_right h',hv,hv]
  exact h

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem orbitRows_val (F : Cell → Lin) (T : Chart) (s j : ℕ)
    (h : ∀ z ∈ disc j, Six.val u (F z) = 6912 * input u j z) :
    Six.val u (orbitRows F T s j) = 6912 * oddSum T (input u) s j := by
  have hsym := input_sym (n:=n) (by unfold side at hn; omega) hg hu j
  rw [orbitRows,collect_val,cell_sum,oddSum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [h _ (rep_disc hz),hsym.at_rep,mul_left_comm]

def thinFifth (z : Cell) : Lin :=
  Lin.mul (sign z) (if z = (0,0) then Six.upperPart (Six.treeAt home)
                    else Six.sparse5 (site z))

theorem thinFifth_val {z : Cell} (hz : z ∈ disc 5) :
    Six.val u (thinFifth z) = 6912 * input u 5 z := by
  rw [thinFifth,Six.val_mul,sign_cast,input]
  split
  · subst z
    rw [Six.origin_five hn hg hu]
    have hsite : site (0,0) = home := by decide
    rw [hsite]
    ring
  rw [Six.sparse5_val hn hg hu (disc_close hz 6 (by decide))]
  ring

def folded (T : Chart) :=
  orbitRows firstRow T 1 1 ++ orbitRows thirdRow T 2 3 ++ orbitRows thinFifth T 3 5

theorem folded_val (T : Chart) : Six.val u (folded T) = Six.val u (odds T) := by
  rw [folded,Six.val_append,Six.val_append,odds_val hn hg hu,oddPart,
    orbitRows_val hn hg hu _ T 1 1 (fun _ => first_row_val hn hg hu),
    orbitRows_val hn hg hu _ T 2 3 (fun _ => third_row_val hn hg hu),
    orbitRows_val hn hg hu _ T 3 5 (fun _ => thinFifth_val hn hg hu)]
  ring

end Bilayer.Layer
