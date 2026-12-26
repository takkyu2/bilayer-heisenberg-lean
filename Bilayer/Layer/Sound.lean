module

public import Bilayer.Layer.Ceiling
public import Bilayer.Layer.Angle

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

/-- The plane-averaged dynamical measure satisfies all conditions of the
isotropic frequency calculation, with inverse weight equal to one. -/
theorem on_sheet (hn : 10 < side n) (hg : 0 ≤ g) (hg' : g ≤ 4)
    (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k)
    (hp : ∀ p F, (∀ x, 0 ≤ x → 0 ≤ F x) → 0 ≤ I p F)
    (hi : ∀ p, 0 < lambda g p → ∀ A : ℝ, 0 ≤ A →
      ∀ F, (∀ x : ℝ, 0 < x → F x*x ≤ A) → I p F ≤ A/(2*lambda g p))
    (q : Rung n) : Sound (input u) 1 (angle q.1) (angle q.2) (average I q) := by
  have h₁ := grid_odd hu (show Odd 1 from by decide) (by omega) hI q
  have h₃ := grid_odd hu (show Odd 3 from by decide) (by omega) hI q
  have h₅ := grid_odd hu (show Odd 5 from by decide) (by omega) hI q
  have h : Controls (average I q) :=
    ⟨limits_of_eligible (eligible hg' hu) h₁ h₃ h₅,fun hf => average_pos hp q hf⟩
  refine ⟨h,by norm_num,angle_mem _,angle_mem _,?_,h₁,h₃,h₅⟩
  intro hm
  have hq : q ≠ 0 := by
    rintro rfl
    simp [angle,distance] at hm
  rw [angle_dispersion]
  exact ⟨fun h' => h.mono h',average_inverse hg hi q hq⟩

theorem sheet_exists (hn : 10 < side n) (hg : 0 ≤ g) (hg' : g ≤ 4)
    (hu : Ground (box n g) u) :
    ∃ I : Mode n → Rule,
      (∀ p k, I p (Pole.mono k) = spectrum u p k) ∧
      (∀ p t, 0 < t → I p (ray t) = resolvent u p t) ∧
      ∀ q, Sound (input u) 1 (angle q.1) (angle q.2) (average I q) := by
  obtain ⟨I,hI,ht,hp,hi⟩ := spectral_rule (by unfold side at hn; omega) hg hu
  exact ⟨I,hI,ht,on_sheet hn hg hg' hu hI hp hi⟩

end Bilayer.Layer
