module

public import Bilayer.Duplex.Apart
public import Bilayer.Duplex.Series
public import Bilayer.Duplex.Lookup
public import XXZ.TraceTable

/-! Table for operators on both layers, adapted from Bilayer.Reduction.Table. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {j k : ℕ} {a b : Dots.Report} {x : World → ℝ}

theorem skip_eq (hi : Dots.Fit (Dots.tile k)) (hj : Dots.Fit (Dots.tile j)) (h : Bands.Spins.skip k j) :
    ∀ᶠ w in large, full w (Dots.tile k) (Dots.tile j) = 0 := by
  simp only [Bands.Spins.skip,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  have he : Dots.odd (Dots.tile k) ≠ Dots.odd (Dots.tile j) := by
    have hl (n v) : (Dots.pixels n v).length = n := by
      induction n generalizing v <;> simp_all only [Dots.pixels,List.length_cons,List.length_nil]
    simp only [Dots.odd,Dots.tile,hl]
    intro he
    have hu (a b : ℕ) (h : (a%2 == 1) = (b%2 == 1)) : a%2 = b%2 := by
      by_cases ha : a%2 = 1
      · rw [ha,beq_self_eq_true] at h
        have := eq_of_beq h.symm
        omega
      have : b%2 ≠ 1 := fun hb => ha (eq_of_beq (by rwa [hb,beq_self_eq_true] at h))
      omega
    have hh := hu _ _ he
    have hn : (k/8)%2 ≠ (j/8)%2 := by
      intro hq
      have hb := Nat.beq_eq.mpr hq
      rw [h.2] at hb
      contradiction
    omega
  have hr := Bands.Spins.no_intersection h.1
  filter_upwards [vanish_gram hi hj he hr .x,vanish_gram hi hj he hr .y,
    vanish_gram hi hj he hr .z] with w hx hy hz
  rw [full,hx,hy,hz,add_zero,add_zero]

variable (D : Dots.Index) (R : Atlas.Book) (f : Dots.Atlas.Script)
open Bands.Spins (Terms)

def rowCost (i : ℕ) : Terms → ℕ → Dots.Report
  | [], _ => Dots.blank
  | a::u, n =>
    bif Bands.Spins.skip i a.1 then rowCost i u n
    else Dots.sumR (Dots.mulR a.2 (Atlas.query R D f i a.1 n)) (rowCost i u (Nat.succ n))

def areaCost (r : Terms) : Terms → List ℕ → Dots.Report
  | [], _ => Dots.blank
  | a::u, v =>
    Dots.sumR (Dots.mulR a.2 (rowCost D R f a.1 r (v.headD 0))) (areaCost r u v.tail)
variable {l r : Bands.Spins.Terms}

theorem inner_ok (hi : Dots.Fit (Dots.tile k)) (hr : Bands.Spins.Good r) (n : ℕ) :
    Comes D (rowCost D R f k r n) (fun w => Dots.val (fun j => full w (Dots.tile k) (Dots.tile j)) r) := by
  induction r generalizing n with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons b r ih =>
    have hx := hr _ List.mem_cons_self
    have hu : Bands.Spins.Good r := fun a ha => hr _ (List.mem_cons_of_mem _ ha)
    simp only [rowCost,cond_eq_ite]
    split
    · rename_i h
      filter_upwards [skip_eq hi hx h,ih hu n] with w hw h'
      rw [Dots.val,Dots.total_cons,hw,mul_zero,zero_add]
      exact h'
    exact ((Atlas.query_ok _ _ _ _ _ _).mul _).add (ih hu _)

def paired (w : World) (l r : Bands.Spins.Terms) :=
  Dots.bil l r (fun i j => full w (Dots.tile i) (Dots.tile j))

theorem outer_ok (hl : Bands.Spins.Good l) (hr : Bands.Spins.Good r) (v : List ℕ) :
    Comes D (areaCost D R f r l v) (fun w => paired w l r) := by
  induction l generalizing v with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih =>
    have hu : Bands.Spins.Good l := fun b hb => hl _ (List.mem_cons_of_mem _ hb)
    have hh := ((inner_ok D R f (hl a List.mem_cons_self) hr (v.headD 0)).mul a.2).add
      (ih hu v.tail)
    filter_upwards [hh] with w hw
    simp only [areaCost,paired,Dots.bil,Dots.val,Dots.total_cons,← Dots.total_mul,mul_assoc] at hw ⊢
    exact hw

end Sheet
end XY.Square.Layers.Both
