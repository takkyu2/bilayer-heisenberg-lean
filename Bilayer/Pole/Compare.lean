module

public import Bilayer.Pole.Basis

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole

open RP XY.Square.Mirror

variable {n : ℕ} {g : ℝ} {M : Wall n} {v : XY.Wave (Vertex n)}

/-! Compare both reflected states on pairs of physical bonds.  Bonds
crossing the cut are fixed, but their two copies are kept in the sum. -/

def variation (M : Wall n) (v : XY.Wave (Vertex n)) (i j : Vertex n) :=
  bare (1/2) 1 ((divide M).first v) i j + bare (1/2) 1 ((divide M).second v) i j -
    2 * bare (1/2) 1 v i j

theorem change_symm (M : Wall n) (v : XY.Wave (Vertex n)) (i j : Vertex n) :
    variation M v i j = variation M v j i := by
  simp only [variation,bare_comm _ _ _ i j]

theorem joint_change (M : Wall n) (v : XY.Wave (Vertex n)) {i j : Vertex n}
    (hi : bank M i = true) (hj : bank M j = true) (hne : i ≠ j) :
    variation M v i j + variation M v (flipSite M i) (flipSite M j) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := (divide M).inside 1 (1/2) 1 v
    (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) (fun e => hne (congrArg Subtype.val e))
  change variation M v ((divide M).l ⟨i,hi⟩) ((divide M).l ⟨j,hj⟩) +
    variation M v ((divide M).r ⟨i,hi⟩) ((divide M).r ⟨j,hj⟩) = 0
  rw [variation,variation,h₁,h₂,h₃,h₄]
  ring

theorem through (M : Wall n) (hv : XY.mass v = 1) {i : Vertex n}
    (hi : bank M i = true) : variation M v i (flipSite M i) ≤ 0 := by
  let k : kept M := ⟨i,hi⟩
  have hh := ((divide M).through (z:=1) (by simp) (t:=1/2) (K:=1)
    (by norm_num) (by norm_num) v hv k).2
  have hl : 0 ≤ levy 1 (1/2) 1 v ((divide M).l k) ((divide M).r k) := by
    unfold levy
    positivity
  rw [XY.Square.Mirror.cost] at hh
  change variation M v ((divide M).l k) ((divide M).r k) ≤ 0
  unfold variation
  linarith only [hh,hl]

theorem comparison (M : Wall n) (hv : XY.mass v = 1) (e : Bond n) :
    variation M v (firstSite e) (lastSite e) +
      variation M v (firstSite (flipLink M e)) (lastSite (flipLink M e)) ≤ 0 := by
  have hs : firstSite (flipLink M e) = flipSite M (lastSite e) := rfl
  have ht : lastSite (flipLink M e) = flipSite M (firstSite e) := by
    exact Prod.ext (translate_flip M e.1 e.2) rfl
  rw [hs,ht,change_symm _ _ (flipSite M (lastSite e))]
  by_cases he : bank M (firstSite e) = bank M (lastSite e)
  · have hn : firstSite e ≠ lastSite e := by simp [firstSite,lastSite]
    by_cases hi : bank M (firstSite e) = true
    · exact (joint_change M v hi (he.symm.trans hi) hn).le
    have h₁ : bank M (flipSite M (firstSite e)) = true := by simp [bank_flip,hi]
    have h₂ : bank M (flipSite M (lastSite e)) = true := by simp [bank_flip,← he,hi]
    have hh := joint_change M v h₁ h₂ (fun h => hn ((flip_involutive M).injective h))
    rw [flip_involutive M _,flip_involutive M _,add_comm] at hh
    exact hh.le
  rw [← across M e he,flip_involutive M _,change_symm _ _ (flipSite M (firstSite e))]
  suffices h : variation M v (firstSite e) (flipSite M (firstSite e)) ≤ 0 by linarith
  by_cases hi : bank M (firstSite e) = true
  · exact through _ hv hi
  have h₁ : bank M (flipSite M (firstSite e)) = true := by simp [bank_flip,hi]
  have hh := through M hv h₁
  rwa [flip_involutive M _,change_symm] at hh

theorem reflected (M : Wall n) (g : ℝ) (hv : XY.mass v = 1) :
    expectation g ((divide M).first v) + expectation g ((divide M).second v) ≤
      2*expectation g v := by
  let f := fun e : Bond n => amount g e * variation M v (firstSite e) (lastSite e)
  have h (e : Bond n) : f e + f (swapLinks M e) ≤ 0 := by
    unfold f
    change _ + amount g (flipLink M e) * _ ≤ 0
    rw [amount_flip,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos ((box n g).nn e.2) (comparison M hv e)
  have k := sum_nonpos (s:=univ) (fun x _ => h x)
  rw [sum_add_distrib,Equiv.sum_comp (swapLinks M) f] at k
  have hm : ∑ e, f e ≤ 0 := by linarith only [k]
  rw [← sub_nonpos,expand,expand,expand,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hm
  intro e _
  simp only [term,joint_value,Cut.first_mass,Cut.second_mass,f,variation]
  ring

end Bilayer.Pole
