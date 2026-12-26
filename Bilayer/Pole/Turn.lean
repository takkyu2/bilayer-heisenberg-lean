module

public import Bilayer.Pole.Invert

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


/-- A single momentum reflection suffices because the spectrum was already
averaged over the exchange of axes. -/
def mirrorX (p : Mode n) : Mode n := ((-p.1.1,p.1.2),p.2)

theorem mirrorX_invol (n : ℕ) : Function.Involutive (mirrorX (n:=n)) := by
  intro p
  simp [mirrorX]

def pairChar (x : Addr) (p : Mode n) := (character p x + character (flipM p) x)/2

theorem mirrorX_pair (p : Mode n) (x : Addr) :
    pairChar x p + pairChar x (mirrorX p) = 2 * orbit x p := by
  rcases p with ⟨⟨a,b⟩,s⟩
  rcases x with ⟨⟨i,j⟩,t⟩
  simp [pairChar,character,mirrorX,flipM,orbit,dihedral,charC,wrap,
    cosC,neg_mul,unitC_add,unitC_neg]
  ring

theorem mirrorX_sum (w : Mode n → ℝ) (hw : ∀ p, w (mirrorX p) = w p) (x : Addr) :
    ∑ p, w p * pairChar x p = ∑ p, w p * orbit x p := by
  have he : (∑ p, w p * pairChar x (mirrorX p)) = ∑ p, w p * pairChar x p :=
    Fintype.sum_equiv (mirrorX_invol n).toPerm _ _ fun p => by
      change _ = w (mirrorX p) * pairChar x (mirrorX p)
      rw [hw]
  have hd : (∑ p, w p * pairChar x p) + (∑ p, w p * pairChar x (mirrorX p)) =
      2 * ∑ p, w p * orbit x p := by
    simp only [← sum_add_distrib,← mul_add,mirrorX_pair,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he] at hd
  linarith

theorem orbit_orient (p : Mode n) (x : Addr) (f : Frame) :
    orbit (orient f x) p = orbit x p := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [orbit,dihedral,orient,turnCell,mul_neg,add_comm]

theorem reach_orient (f : Frame) (x : Addr) :
    orient f x ∈ reachSet k ↔ x ∈ reachSet k := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [in_reach,orient,turnCell,add_comm]

theorem reindex_reach (f : Frame) (h : Addr → ℝ) :
    (∑ x ∈ reachSet k, h (orient f x)) = ∑ x ∈ reachSet k, h x := by
  refine sum_bij' (fun x _ => orient f x) (fun x _ => orient (undo f) x)
    (fun x hx => (reach_orient _ _).mpr hx) (fun x hx => (reach_orient _ _).mpr hx)
    (fun x _ => undo_orient f x) ?_ (fun _ _ => rfl)
  intro x _
  have ht : undo (undo f) = f := by revert f; decide +kernel
  simpa only [ht] using undo_orient (undo f) x

end Bilayer.Pole
