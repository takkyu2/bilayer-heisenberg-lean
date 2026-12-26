module

public import Bilayer.Triplet.Shield

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # Rational checks for a uniform gap above 6.97 -/

theorem bills_mono {s s' p p' b v : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hs : 0 ≤ s) (hs' : s ≤ s')
    (hp : 0 ≤ p) (hp' : p ≤ p') (hb : 0 ≤ b) (ht : s-credit u ≤ s'-credit v) :
    vacuumBill z u s p b ≤ vacuumBill z v s' p' b ∧
    vacantBill z s p b - credit u ≤ vacantBill z s' p' b - credit v ∧
    doubleCost z s p + fall z s b + credit u ≤ doubleCost z s' p' + fall z s' b + credit v := by
  have hu' : 0 ≤ v := hu.trans hv
  have hn := hs.trans hs'
  have hm := hp.trans hp'
  constructor
  · unfold vacuumBill expMass fall credit
    gcongr
  constructor
  · have h₁ : sharedCost z s p * s ≤ sharedCost z s' p' * s' := by
      unfold sharedCost expMass
      gcongr
    have h₂ : fall z s b ≤ fall z s' b := by unfold fall; gcongr
    have h₃ : s*fall z s p ≤ s'*fall z s' p' := by unfold fall; gcongr
    unfold vacantBill
    linarith only [h₁,h₂,h₃,ht]
  unfold doubleCost expMass fall credit
  gcongr

def alpha := Real.sqrt (545/1000)
theorem alpha_pos : 0 < alpha := by unfold alpha; positivity
theorem alpha_sq : alpha^2 = 545/1000 := Real.sq_sqrt (by norm_num)

def topRatio := (13935:ℝ)/100000
def width := (318:ℝ)/1000
def maxVac := (11408:ℝ)/10000

set_option maxHeartbeats 650000 in
theorem upper_checks (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) width) :
    let s := 3*stake alpha topRatio + (width-b)
    let p := stake alpha topRatio + b
    vacuumBill alpha topRatio s p b ≤ maxVac ∧
    vacantBill alpha s p b - credit topRatio ≤ 695/100/4 ∧
    doubleCost alpha s p + fall alpha s b + credit topRatio ≤ 2*(695/100/4) := by
  have h₂ := mul_le_mul_of_nonneg_right hb.2 hb.1
  have h₃ := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg b)
  have h₄ := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hb.1 3)
  have hc := pow_nonneg hb.1 3
  dsimp only
  unfold vacuumBill vacantBill doubleCost sharedCost expMass credit fall stake maxVac topRatio
  rw [alpha_sq]
  unfold width at *
  ring_nf at h₂ h₃ h₄ ⊢
  constructor
  · linarith only [hb.1,hb.2,h₂,h₃,h₄]
  constructor
  · linarith only [hb.1,h₂,hc]
  linarith only [hb.1,h₂]

theorem admissible_697 : admissible alpha topRatio width maxVac (695/100) := by
  intro u hu b hb
  have hq : 0 ≤ stake alpha u := by have := hu.1; unfold stake; positivity
  have he : stake alpha u ≤ stake alpha topRatio := by
    unfold stake
    gcongr
    exact hu.2
  have ht : 3*stake alpha u + (width-b) - credit u ≤
      3*stake alpha topRatio + (width-b) - credit topRatio := by
    unfold stake credit
    rw [alpha_sq]
    linarith [hu.2]
  have hs := sub_nonneg.mpr hb.2
  obtain ⟨h₁,h₂,h₃⟩ := bills_mono (z:=alpha) hu.1 hu.2 (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)) (width-b))
    (add_nonneg hq hb.1) (add_le_add_left he b) hb.1 ht
  obtain ⟨h₄,h₅,h₆⟩ := upper_checks b hb
  have hc : 0 ≤ credit u := by unfold credit; have := hu.1; positivity
  exact ⟨h₁.trans h₄,by linarith only [h₂,h₅],by linarith only [h₃,h₆,hc]⟩

theorem box_697 (hn : 0 < n) (hg : 697/100 ≤ g) {x : Wave (box n g)} (hx : Ground (box n g) x) :
    RayleighGap (box n g) x (g-695/100) := by
  refine improved_gap hn alpha_pos ?_ ?_ (by linarith) ?_ admissible_697 ?_ ?_ ?_ hx
  all_goals norm_num [width,topRatio,maxVac,credit]
  linarith

theorem gap_697 (hg : 697/100 ≤ g) : UniformGap g (g-695/100) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact box_697 h hg hx

end Bilayer.Triplet
