module

public import Bilayer.Layer.Window
public import Bilayer.Layer.Fold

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

/-! Plane probes with fixed layer character.  The opposite physical layer
has the opposite colour bit.  The sum over both characters in row_nonneg
is retained, with one of its summands zero. -/

def crossSite (z : Cell) : Addr := (z,!flag z)

def crossInput (u : Wave (box n g)) (k : ℕ) (z : Cell) : ℝ :=
  -phase z * around u k (crossSite z)

def branchInput (u : Wave (box n g)) (k : ℕ) (s : Bool) (z : Cell) :=
  input u k z + sublatticeSign s * crossInput u k z

def selectRule (s : Bool) (I : Mode n → Rule) (p : Mode n) : Rule :=
  if p.2 = s then I p + I p else 0

theorem cov_cross (z : Cell) (p : Mode n) :
    -phase z * orbit (crossSite z) p = sublatticeSign p.2 * cov z p := by
  rw [cov_eq]
  unfold orbit crossSite site tau phase
  cases p.2 <;> cases flag z <;> simp [sublatticeSign]

theorem select_rule (s : Bool) (I : Mode n → Rule) (p : Mode n) (F : ℝ → ℝ) :
    selectRule s I p F = (1+sublatticeSign s*sublatticeSign p.2) * I p F := by
  unfold selectRule
  cases s <;> cases h : p.2 <;> norm_num [sublatticeSign] <;> ring

theorem observe_select (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (k : ℕ) (s : Bool) :
    observe (selectRule s I) (Pole.mono k) = branchInput u k s := by
  funext z
  rw [branchInput,← observe_mono hI,crossInput,← orbit_mean]
  simp only [observe,select_rule,hI,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun p _ => ?_
  have hc := cov_cross z p
  rw [← mul_assoc (-phase z),hc]
  ring

theorem select_sym (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (k : ℕ) (s : Bool) (p : Mode n) :
    selectRule s I (flipM p) (Pole.mono k) = selectRule s I p (Pole.mono k) := by
  rw [select_rule,select_rule,hI,hI,Dynamic.spectrum,Dynamic.spectrum,flip_inv,add_comm
    (densityAt u (flipM p) k)]
  rfl

variable {ι : Type} [Fintype ι]

theorem single_face (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (s t b : Bool) (k : ℕ) (r : ι → CellIndex) (f : ι → ℝ)
    (hr : ∀ i, k + (r i).1 + k ≤ n) :
    0 ≤ (-1:ℝ)^k * ∑ p, face t b (fun i => shiftedPoint k (r i)) f p *
      selectRule s I p (Pole.mono (2*k)) := by
  let R := fun i => shiftedPoint k (r i)
  by_cases h : s = t
  · subst t
    have hh := face_even hg hu s b (r:=R) (k:=k) f
      (fun i => ⟨Nat.le_add_right _ _,hr i⟩)
    have hterm (p : Mode n) :
        face s b R f p * selectRule s I p (Pole.mono (2*k)) =
          face s b R f p * spectrum u p (k+k) + face s b R f p * spectrum u p (k+k) := by
      by_cases he : p.2 = s
      · simp only [selectRule,he,↓reduceIte,LinearMap.add_apply,hI,two_mul,mul_add]
      simp [face,he]
    change 0 ≤ (-1:ℝ)^k * ∑ p, face s b R f p * selectRule s I p (Pole.mono (2*k))
    simp only [hterm,sum_add_distrib,mul_add]
    exact add_nonneg hh hh
  have hterm (p : Mode n) :
      face t b R f p * selectRule s I p (Pole.mono (2*k)) = 0 := by
    by_cases he : p.2 = t
    · simp [selectRule,he,Ne.symm h]
    simp [face,he]
  change 0 ≤ (-1:ℝ)^k * ∑ p, face t b R f p * selectRule s I p (Pole.mono (2*k))
  simp [hterm]

theorem branch_even (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (s b : Bool) (k : ℕ) (r : ι → CellIndex) (f : ι → ℝ)
    (hr : ∀ i, k + (r i).1 + k ≤ n) :
    0 ≤ (-1:ℝ)^k * rowForm k b r f (branchInput u (2*k) s) := by
  obtain ⟨I,hI,_⟩ := spectral_rule hn hg hu
  rw [← observe_select hI]
  apply row_nonneg (select_sym hI _ s)
  exact fun t => single_face hg hu hI s t b k r f hr

end Bilayer.Layer
