module

public import Bilayer.Triplet.Accounts
public import Bilayer.Triplet.Monotone

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # The gap for g ≥ 6.61 by retaining forbidden products -/

namespace Contact

def a := Real.sqrt (468/1000)
theorem pos : 0 < a := by unfold a; positivity
theorem sq : a^2 = 468/1000 := Real.sq_sqrt (by norm_num)

def U := (14643:ℝ)/100000
def r := (29:ℝ)/100
def V := (989:ℝ)/1000

set_option maxHeartbeats 750000 in
theorem top (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) r) :
    let s := 3*stake a U + (r-b)
    let p := stake a U + b
    vacuumBill a U s p b ≤ 2 ∧
    vacantBill a s p b - credit U ≤ 66/10/4 ∧
    doubleCost a s p + fall a s b - credit U ≤ 2*(66/10/4) := by
  have h₂ := mul_le_mul_of_nonneg_right hb.2 hb.1
  have h₃ := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg b)
  have h₄ := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hb.1 3)
  have hc := pow_nonneg hb.1 3
  dsimp only
  unfold vacuumBill vacantBill doubleCost sharedCost expMass credit fall stake U
  rw [sq]
  unfold r at *
  ring_nf at h₂ h₃ h₄ ⊢
  constructor
  · linarith only [hb.1,hb.2,h₂,h₃,h₄]
  constructor
  · linarith only [hb.1,h₂,hc]
  linarith only [hb.1,h₂]

theorem adm : admissible a U r 2 (66/10) := by
  intro u hu b hb
  have hq : 0 ≤ stake a u := by have := hu.1; unfold stake; positivity
  have he : stake a u ≤ stake a U := by unfold stake; gcongr; exact hu.2
  have ht : 3*stake a u + (r-b) - credit u ≤ 3*stake a U + (r-b) - credit U := by
    unfold stake credit
    rw [sq]
    linarith [hu.2]
  have hs := sub_nonneg.mpr hb.2
  obtain ⟨h₁,h₂,_⟩ := bills_mono (z:=a) hu.1 hu.2 (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)) (r-b))
    (add_nonneg hq hb.1) (add_le_add_left he b) hb.1 ht
  obtain ⟨h₄,h₅,h₆⟩ := top b hb
  have h₃ := two_mono pos hu hb
  exact ⟨h₁.trans h₄,by linarith only [h₂,h₅],by linarith only [h₃,h₆]⟩

set_option maxHeartbeats 3000000 in
theorem split_bound (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) r) :
    ∃ m : ℕ, slope m r b ≤ 7*b ∧ net a U r b - credit U * slope m r b ≤ V := by
  have split (l h : ℝ) (hl : l ≤ b) (hh : b ≤ h) :
      0 ≤ (b-l)*(h-b) ∧ 0 ≤ b*((b-l)*(h-b)) ∧ 0 ≤ b^2*((b-l)*(h-b)) := by
    have h' := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
    exact ⟨h',mul_nonneg hb.1 h',mul_nonneg (sq_nonneg _) h'⟩
  have h₀ := hb.1
  have h₄ := hb.2
  rcases le_total b (r/4) with h₁|h₁
  · use 0; have h := split _ _ h₀ h₁
    unfold slope net vacuumBill expMass fall stake credit
    rw [sq]; unfold U V r at *
    norm_num at h ⊢
    constructor <;> linarith only [h₀,h₁,h]
  rcases le_total b (r/2) with h₂|h₂
  · use 1; have h := split _ _ h₁ h₂
    unfold slope net vacuumBill expMass fall stake credit
    rw [sq]; unfold U V r at *
    norm_num at h ⊢
    constructor <;> linarith only [h₁,h₂,h]
  rcases le_total b (3*r/4) with h₃|h₃
  · use 2; have h := split _ _ h₂ h₃
    unfold slope net vacuumBill expMass fall stake credit
    rw [sq]; unfold U V r at *
    norm_num at h ⊢
    constructor <;> linarith only [h₂,h₃,h]
  use 3; have h := split _ _ h₃ h₄
  unfold slope net vacuumBill expMass fall stake credit
  rw [sq]; unfold U V r at *
  norm_num at h ⊢
  constructor <;> linarith only [h₃,h₄,h]

theorem checked : accounts a U r V := by
  intro u hu b hb
  obtain ⟨m,hx,hv⟩ := split_bound b hb
  exact ⟨m,sub_le_iff_le_add.mp ((net_mono pos hu hb hx).trans hv)⟩

end Contact

theorem box_661 (hn : 0 < n) (hg : 661/100 ≤ g) {x : Wave (box n g)} (hx : Ground (box n g) x) :
    RayleighGap (box n g) x (g-66/10) := by
  refine gap_net hn Contact.pos ?_ ?_ (by linarith) ?_ Contact.adm Contact.checked ?_ ?_ ?_ hx
  all_goals norm_num [Contact.r,Contact.U,Contact.V,credit]
  linarith

theorem gap_661 (hg : 661/100 ≤ g) : UniformGap g (g-66/10) := by
  intro n x hx
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    intro v hv
    have hm := scaled_bound (n:=0) (by unfold cost; norm_num; linarith) hx v hv
    exact (mul_le_mul_of_nonneg_right (by unfold cost; norm_num; linarith) (mass_nonneg v)).trans hm
  exact box_661 h hg hx

end Bilayer.Triplet
