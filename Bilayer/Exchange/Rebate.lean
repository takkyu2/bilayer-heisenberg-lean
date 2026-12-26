module

public import Bilayer.Exchange.Price
public import Bilayer.Marker.Segment

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

def value (z y : ℝ) := 817/1000 + (1+y)*ratio z*y

def shift (z u A b : ℝ) (d : ℕ) :=
  if d = 0 then 0 else value z (singleMax z u A)*b

theorem exchange (hz : 0 < z) (hz' : z^2 ≤ 1/2) (u : ℝ)
    {a h x y : ℝ} (B : ℝ)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hs : x+h ≤ a) (hb : h ≤ b) :
    price z u x y (B+h) + value z y*b ≤ price z u a y (B+b) := by
  have hq := q_pos hz
  have hq' : q z ≤ 1/2 := by
    unfold q
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 3)]
    linarith [show (1:ℝ) ≤ Real.sqrt 3 by norm_num]
  have ha : 0 ≤ value z y := by unfold value ratio; positivity
  have hc : 0 ≤ 1/(2*q z) + 2*y/(3*q z) - value z y := by
    apply sub_nonneg.mpr
    unfold value ratio
    generalize q z = Q at hq hq' ⊢
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hy' hy]
  apply sub_nonneg.mp
  exact (add_nonneg (mul_nonneg ha (sub_nonneg.mpr hs))
    (mul_nonneg hc (sub_nonneg.mpr hb))).trans_eq (by
      unfold price value
      ring)

def rate (z u A B : ℝ) (d : ℕ) :=
  price z u (room z u A (d+1)) (singleMax z u A) B

theorem raised_rate (d : ℕ) (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    {p h : ℝ} (hy : 0 ≤ singleMax z u A + (r-b))
    (hy' : singleMax z u A + (r-b) ≤ 1) (hb : h ≤ b)
    (hp : if d = 0 then p = r-b ∧ h = b else p+h ≤ r-b) :
    price z u (room z u A (d+1)+p) (singleMax z u A+(r-b)) (B+h) ≤
      rate z u (A+(r-b)) (B+b) d - shift z u (A+(r-b)) b d := by
  have he : singleMax z u A+(r-b) = singleMax z u (A+(r-b)) := by unfold singleMax; ring
  unfold rate shift
  by_cases hd : d = 0
  · rw [ite_eq_left hd] at hp ⊢
    rw [hp.1,hp.2,he,sub_zero,room,room,add_assoc]
  rw [ite_eq_right hd] at hp ⊢
  rw [le_sub_iff_add_le,← he]
  apply exchange hz hz' _ B hy hy' _ hb
  rw [room,room]
  linarith only [hp]

set_option maxHeartbeats 650000 in
theorem increase (hc : Control z u A B C) (hy : Profile Y r b)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hy' : singleMax z u A + (r-b) ≤ 1)
    (hj : j ∈ links i) (hm : j ∉ M) (hi : Filled i T) (hj' : Clear j T) :
    total (remnant z u i j (trimmed M i j (C+Y)) T -
      remnant z u i j (trimmed M i j C) T) ≤
      (rate z u (A+(r-b)) (B+b) (degree M i) -
      shift z u (A+(r-b)) b (degree M i) -
      rate z u A B (degree M i)) * total T := by
  obtain ⟨p,h,hi₁,hb₁,hh,hb,hp⟩ := allowance hy hn hz hj hm
  have ha := hc.trimmed_single hn hz hu M hj
  rw [degree_insert hj hm] at ha
  have hs := single_change ha hi₁
  have he := (just_error hy z).trimmed_general hn hz le_rfl M (link_symm hj)
  simp [stake] at he
  have h₀ := single_change (hc.trimmed_general hn hz hu M (link_symm hj)) he
  rw [trimmed_swap,trimmed_swap M j i (C+Y)] at h₀
  have ht : Change (single j i (trimmed M i j C))
      (single j i (trimmed M i j (C+Y))) (singleMax z u A) (singleMax z u A+(r-b)) := h₀
  have hc' := hy.terminal hc
  have hx := combined hz (link_ne hj) hu hu' (trimmed_vac ..) (trimmed_vac ..)
    hs ht (both_change (hc.trimmed_joint hn hz M hj) hb₁)
    (hc.trimmed_iso M i j) (hc'.trimmed_iso M i j)
    (by rw [trimmed_swap]; exact hc.trimmed_iso ..)
    (by rw [trimmed_swap]; exact hc'.trimmed_iso ..) hi hj'
  rw [sub_mul]
  exact hx.2.trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (raised_rate (B:=B) _ hz hz' ht.hi hy' hb hp)
      (total_nonneg T)) le_rfl)


end Bilayer.Triplet.Cluster.Marker.Exchange
