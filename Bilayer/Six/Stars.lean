module

public import Bilayer.Six.Line

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

open RP (Link)

/-- Three incident stars with their common edges counted only once.
The three central sites need not be distinct. -/
theorem supported_three (a b c : Site P) (F : Link P → ℝ)
    (h : ∀ q, ¬touches a q → ¬touches b q → ¬touches c q → F q = 0) :
    (∑ q, F q) =
      (∑ d, F (incident a d)) +
      (∑ d, if a=b ∨ a=nbr b d then 0 else F (incident b d)) +
      ∑ d, (if (a=c ∨ a=nbr c d) ∨ (b=c ∨ b=nbr c d) then 0 else F (incident c d)) := by
  have hb := touching_sum b fun q => if touches a q then 0 else F q
  have hc := touching_sum c fun q => if touches a q ∨ touches b q then 0 else F q
  simp only [touches_incident] at hb hc
  rw [← touching_sum,← hb,← hc,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases ha : touches a q
  · simp [ha]
  by_cases hb' : touches b q
  · simp [ha,hb']
  by_cases hc' : touches c q
  · simp [ha,hb',hc']
  simp [ha,hb',hc',h q ha hb' hc']

def stars (a b c : Site P) (K : Site P → Site P → ℝ) :=
  fromSite a (K a) +
  fromSite b (fun y => if a=b ∨ a=y then 0 else K b y) +
  fromSite c (fun y => if (a=c ∨ a=y) ∨ (b=c ∨ b=y) then 0 else K c y)

theorem energy_stars {z : ℂ} (hz : ‖z‖ = 1) {w : Wave P} (hw : Ground P w)
    (ha : aligned z w) (i a b j c d : Site P) :
    6 * prodR (weighted w i a b) (L w (weighted w j c d)) =
      stars j c d (switch w i a b j c d) := by
  let F (q : Link P) := P.w q.2 * switch w i a b j c d (src q) (dst q)
  have h (q : Link P) (hj : ¬touches j q) (hc : ¬touches c q) (hd : ¬touches d q) :
      F q = 0 := by
    simp only [touches,not_or] at hj hc hd
    exact mul_eq_zero_of_right _ (switch_off hz ha i a b hj.1 hj.2 hc.1 hc.2 hd.1 hd.2)
  have hs (x : Site P) (t : Fin 5) : F (incident x t) =
      P.w t * switch w i a b j c d x (nbr x t) := by
    unfold F switch
    rw [show perm (src (incident x t)) (dst (incident x t)) = perm x (nbr x t) from end_link _ _]
    rfl
  rw [energy_pair hw]
  change (∑ q, F q) = _
  rw [supported_three j c d F h]
  simp only [stars,fromSite,hs,mul_ite,mul_zero]

end Bilayer.Dynamic.Six
