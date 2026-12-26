module

public import Bilayer.Weak.Loss

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype



/-! # Trial waves obtained by a global spin reversal in the opposite plane -/

def invert (P : Period) : Equiv.Perm (Config P) where
  toFun σ := fun i => !(σ i)
  invFun σ := fun i => !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

def turn (w : Wave P) : Wave P := fun σ => w (invert P σ)

theorem turn_mass (w : Wave P) : mass (turn w) = mass w :=
  Equiv.sum_comp (invert P) (fun σ => ‖w σ‖^2)

theorem turn_energy (w : Wave P) : energy P (turn w) = energy P w := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => congrArg (_ * ·) ?_
  exact Equiv.sum_comp (invert P) (fun σ => (conj (w σ)*w (σ ∘ exchange P r d)).re)

theorem scale_energy (c : ℂ) (w : Wave P) :
    energy P (c • w) = ‖c‖^2 * energy P w := by
  have h := residue_scale 0 c w
  simpa [residue_self] using h

def pair (v : Wave (plane n)) := tensor v (turn v)

theorem pair_mass (h : mass v = 1) : mass (pair v) = 1 := by
  rw [pair,tensor_mass,turn_mass,h,one_mul]

theorem pair_energy (h : mass v = 1) :
    energy (box n 0) (pair v) = 2 * energy (plane n) v := by
  rw [pair,decouple_energy]
  simp only [(tensor_slices _ _).1,(tensor_slices _ _).2,scale_energy,← Finset.sum_mul]
  change mass (turn v)*energy (plane n) v + mass v * energy (plane n) (turn v) = _
  rw [turn_energy,turn_mass,h,one_mul,two_mul]

end Bilayer.Field
