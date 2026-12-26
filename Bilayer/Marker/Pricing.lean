module

public import Bilayer.Marker.Spread
public import Bilayer.Adjacent.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

def standard (z u A B : ℝ) (d : ℕ) :=
  tariff z u (room z u A (d+1)) (singleMax z u A) B

theorem adjust (hz : 0 < z) (hz' : z^2 ≤ 1/2) (u : ℝ)
    {a h x y : ℝ} (B : ℝ)
    (hy : 0 ≤ y) (hh : 0 ≤ h) (hs : x+h ≤ a) (hb : h ≤ b) :
    tariff z u x y (B+h) + Adjacent.saving z y*b ≤ tariff z u a y (B+b) := by
  have ht := Adjacent.trade_open (u:=u) hz hz' hy hh hs hb
  rw [tariff_eq,tariff_eq] at ht
  have he (X v : ℝ) :
      tariff z u X y (B+v) = tariff z u X y v + B*(1/(6*q z))*y + (1+y)*(B/(2*q z)) := by
    unfold tariff dropPair
    ring
  rw [he,he a b]
  linarith

theorem allowance (hy : Profile Y r b) (hn : 0 < n) (hz : 0 < z)
    (hj : j ∈ links i) (hm : j ∉ M) :
    ∃ p h : ℝ, total (single i j (trimmed M i j Y)) ≤ p ∧
      total (joint i j (trimmed M i j Y)) ≤ h ∧ 0 ≤ h ∧ h ≤ b ∧
      (if degree M i = 0 then p = r-b ∧ h = b else p+h ≤ r-b) := by
  have hg := just_error hy z
  have hh := hg.trimmed_joint hn hz M hj
  simp [deposit] at hh
  by_cases hd : degree M i = 0
  · refine ⟨r-b,b,?_,hh,hy.range.1,le_rfl,by simp [hd]⟩
    simpa [stake] using hg.trimmed_general hn hz le_rfl M hj
  exact ⟨_,_,le_rfl,le_rfl,total_nonneg _,hh,by
    simpa only [ite_eq_right hd] using portion hy hn hz hj hm hd⟩

theorem raise_charge (d : ℕ) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    {p h : ℝ} (hy : 0 ≤ singleMax z u A + (r-b))
    (hh : 0 ≤ h) (hb : h ≤ b)
    (hp : if d = 0 then p = r-b ∧ h = b else p+h ≤ r-b) :
    tariff z u (room z u A (d+1)+p) (singleMax z u A+(r-b)) (B+h) ≤
      standard z u (A+(r-b)) (B+b) d - Adjacent.freeGain z u (A+(r-b)) b d := by
  have he : singleMax z u A+(r-b) = singleMax z u (A+(r-b)) := by unfold singleMax; ring
  unfold standard Adjacent.freeGain
  by_cases hd : d = 0
  · rw [ite_eq_left hd] at hp ⊢
    rw [hp.1,hp.2,he,sub_zero,room,room,add_assoc]
  rw [ite_eq_right hd] at hp ⊢
  rw [le_sub_iff_add_le,← he]
  apply adjust hz hz' _ B hy hh _ hb
  rw [room,room]
  linarith only [hp]

end Bilayer.Triplet.Cluster.Marker
