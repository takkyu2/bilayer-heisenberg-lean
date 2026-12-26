module

public import Bilayer.Cert.Line

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


/-- The angle at a rung is independent of the one in the plane. -/
def angles (a b : ℝ) : Fin 5 → Angle := fun d => if d = 0 then tune b else tune a

def baseGain (a b : ℝ) := ((tune a).c^6 * (tune b).c^2 +
  2 * (tune a).c^3 * (tune b).c * (tune a).s) / 2

def rungGain (a b : ℝ) := ((tune a).c^8 + 2 * (tune a).c^4 * (tune b).s) / 8

theorem gain_angles (a b : ℝ) (d : Fin 5) :
    gain (angles a b) d = if d = 0 then 2*rungGain a b else baseGain a b/2 := by
  have h₁ : (∏ i ∈ (univ : Finset (Fin 5)).erase 0, ((angles a b) i).c) = (tune a).c ^ 4 := by
    rw [prod_congr rfl (g:=fun _ => (tune a).c) (by intro i hi; rw [angles,ite_eq_right (mem_erase.mp hi).1])]
    simp
  by_cases h : d = 0
  · subst d
    rw [ite_eq_left rfl,gain,others,h₁]
    simp [rungGain,angles]
    ring
  have hd : 0 ∈ (univ : Finset (Fin 5)).erase d := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  rw [ite_eq_right h,gain,others,← mul_prod_erase _ _ hd]
  rw [prod_congr rfl (g:=fun _ => (tune a).c) (by intro i hi; rw [angles,ite_eq_right (mem_erase.mp hi).1])]
  rw [prod_const,card_erase_of_mem hd,card_erase_of_mem (mem_univ d),card_univ,Fintype.card_fin]
  simp [angles,h,baseGain]
  ring

theorem tuned_trial (a b : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    Line.Trial g (baseGain a b) (rungGain a b) := by
  intro n hn u hu
  have h := variational (simple_box hn) hu (angles a b)
  simp only [gain_angles,Fin.sum_univ_five,
    show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = 1 from ite_eq_right hn.ne',
    show (box n g).w 2 = 1 from ite_eq_right hn.ne',
    show (box n g).w 3 = 1 from ite_eq_right hn.ne',
    show (box n g).w 4 = 1 from ite_eq_right hn.ne'] at h
  norm_num at h
  linarith

end Bilayer.Cert
