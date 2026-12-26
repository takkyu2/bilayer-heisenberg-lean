module

public import Bilayer.Pole.Cell
public import Bilayer.Signal.Bonds
public import Bilayer.Fourth.Row

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


/-- Prices at displacements are in units of 1/96 of a Pauli row. -/
abbrev Coefficients := List (Addr × ℤ)

def planeTest (l : Coefficients) (s : Bool) (a b : ℝ) :=
  (l.map fun z => (z.2:ℝ) * cellPolynomial z.1 s a b).sum

def rows (k : ℕ) (l : Coefficients) : Lin :=
  l.flatMap fun z => Lin.mul z.2 (Lin.localLin k z.1)

theorem planeTest_nil (p : Mode n) : onGrid (planeTest []) p = 0 := rfl

theorem planeTest_cons (p : Mode n) (z : Addr × ℤ) (l : Coefficients) :
    onGrid (planeTest (z::l)) p = (z.2 : ℝ)*orbit z.1 p + onGrid (planeTest l) p := by
  rw [← cell_onGrid]
  rfl

theorem zeroth_row (hg : 0 ≤ g) (hu : Ground (box n g) u) (x : Addr) :
    Lin.val u (Lin.localLin 0 x) = 96 * around u 0 x := by
  rw [← around_orient u 0 (preferred x home home)]
  simp only [Lin.localLin,ite_true,Lin.val_mul,Lin.val_s hu.1,← mean_zero hg hu]
  push_cast
  ring

def Accepts (k : ℕ) (x : Addr) := k=0 ∨ ((k=2 ∨ k=3) ∧ Close 4 x)

theorem spot (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {x : Addr} (hx : Accepts k x) :
    Lin.val u (Lin.localLin k x) = 96 * around u k x := by
  rcases hx with rfl | ⟨hk,hx⟩
  · exact zeroth_row hg hu _
  exact Lin.localLin_val hn hg hu (.inr hk) hx

theorem rows_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {l : Coefficients} (hl : ∀ z ∈ l, Accepts k z.1) :
    Lin.val u (rows k l) = 96 * 𝔼 p, onGrid (planeTest l) p * spectrum u p k := by
  induction l with
  | nil => simp [rows,planeTest_nil]
  | cons z l ih =>
    have h := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    change Lin.val u (Lin.mul z.2 (Lin.localLin k z.1) ++ rows k l) = _
    simp only [Lin.val_append,Lin.val_mul,spot hn hg hu (hl z (by simp)),h,
      planeTest_cons,add_mul,mul_assoc,expect_add_distrib,← mul_expect,orbit_mean]
    ring

end Bilayer.Pole
