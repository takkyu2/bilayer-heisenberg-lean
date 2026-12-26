module

public import Bilayer.Range.Masked

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # A product phase on independent signs

The pair weights are arbitrary. Later the nonzero angles will be
chosen on opposite sublattices within distance three.
-/

def unit (t : Angle) (b : Bool) : ℂ :=
  t.a + Complex.I * t.b * pm b

def doubled (t : Angle) (b : Bool) : ℂ :=
  t.c + Complex.I * t.s * pm b

theorem unit_same (t : Angle) (b : Bool) : unit t b * conj (unit t b) = 1 := by
  have h : (t.a : ℂ)^2 + (t.b : ℂ)^2 = 1 := by exact_mod_cast t.norm
  cases b <;> simp [unit,pm] <;> linear_combination h +
    (-(t.b:ℂ)^2) * Complex.I_sq

theorem unit_diff (t : Angle) (b : Bool) :
    unit t b * conj (unit t (!b)) = doubled t b := by
  cases b <;> simp [unit,doubled,pm,Angle.c,Angle.s] <;>
    linear_combination (t.b:ℂ)^2 * Complex.I_sq

abbrev Network (P : Period) := Site P → Site P → Angle

def phaseOne (G : Network P) (i j : Site P) (b : Bool) :=
  if i.2 then 1 else unit (G i j) b

def envelope (G : Network P) (k : Config P) : ℂ :=
  ∏ i, ∏ j, phaseOne G i j (k i ^^ k j)

structure Symmetric (G : Network P) : Prop where
  symm (i j) : G i j = G j i
  same (i j : Site P) : i.2 = j.2 → ∀ b, doubled (G i j) b = 1

theorem phase_one (G : Network P) (i j : Site P) (b : Bool) :
    phaseOne G i j b * conj (phaseOne G i j b) = 1 := by
  unfold phaseOne
  split
  · simp
  exact unit_same _ _

theorem trial_envelope (G : Network P) : mass (trial (envelope G)) = 1 := by
  apply trial_mass
  intro k
  simp only [envelope,map_prod,← prod_mul_distrib,phase_one,prod_const_one]

def across (G : Network P) (s : Finset (Site P)) (k : Config P) (i j : Site P) :=
  if i ∈ s ∧ j ∉ s then phaseOne G i j (k i ^^ k j) * conj (phaseOne G i j (!(k i ^^ k j)))
  else 1

def turn (s : Finset (Site P)) (k : Config P) : Config P :=
  fun i => if i ∈ s then !(k i) else k i

theorem cut_phase (G : Network P) (s : Finset (Site P)) (k : Config P) (i j : Site P) :
    phaseOne G i j (k i ^^ k j) * conj (phaseOne G i j (turn s k i ^^ turn s k j)) =
      across G s k i j * across G sᶜ k i j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> cases h : k i <;> cases h' : k j <;>
    simp [across,turn,hi,hj,h,h',phase_one]

theorem phase_law {G : Network P} (h : Symmetric G) (s : Finset (Site P))
    (k : Config P) (i j : Site P) :
    across G s k i j * across G sᶜ k j i =
      if i ∈ s ∧ j ∉ s then doubled (G i j) (k i ^^ k j) else 1 := by
  by_cases he : i ∈ s ∧ j ∉ s
  · simp only [across,mem_compl,not_not,ite_eq_left he.symm,ite_eq_left he]
    rw [Bool.xor_comm (k j),phaseOne,phaseOne,phaseOne,phaseOne,h.symm j i]
    by_cases h' : i.2 = j.2
    · rw [h',← h',h.same i j h']
      cases i.2 <;> simp [unit_diff,h.same i j h']
    cases hi : i.2 <;> cases hj : j.2 <;> simp_all [unit_diff]
  simp [across,he,show ¬(j ∉ s ∧ i ∈ s) by tauto]

theorem envelope_product {G : Network P} (h : Symmetric G) (s : Finset (Site P))
    (k : Config P) :
    envelope G k * conj (envelope G (turn s k)) =
      ∏ j ∈ sᶜ, ∏ i ∈ s, doubled (G i j) (k i ^^ k j) := by
  simp only [envelope,map_prod,← prod_mul_distrib,cut_phase]
  have h₁ : (∏ i, ∏ j, (across G s k i j * across G sᶜ k i j)) =
      ∏ j, ∏ i, (across G s k i j * across G sᶜ k j i) := by
    simp only [prod_mul_distrib]
    rw [prod_comm (f:=across G s k)]
  rw [h₁]
  simp only [phase_law h]
  rw [← prod_subset (subset_univ sᶜ)]
  · refine prod_congr rfl fun j hj => ?_
    simp only [mem_compl.mp hj,not_false_eq_true,and_true,← prod_filter,filter_mem_eq_inter,univ_inter]
  · intro j _ hj
    simp at hj
    simp [hj]

end Bilayer.Range
