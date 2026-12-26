module

public import Bilayer.Diagram.Invariant

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Extracting the nearest bond from a finite polynomial -/

def rate (v : List (ℕ × ℕ)) (t : ℝ) :=
  (v.map fun e => 4 * t^e.1 * e.2).sum

variable {n D : ℕ} {z t : ℝ} {v : List (ℕ × ℕ)} {A : Series} {c : Chart}

theorem rate_nonneg (v : List (ℕ × ℕ)) (ht : 0 ≤ t) : 0 ≤ rate v t := by
  induction v with
  | nil => simp [rate]
  | cons e v ih =>
    rw [rate,List.map_cons,List.sum_cons,← rate]
    exact add_nonneg (by positivity) ih

theorem rate_mono (v : List (ℕ × ℕ)) {u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    rate v t ≤ rate v u := by
  induction v with
  | nil => exact le_rfl
  | cons e v ih =>
    simp only [rate,List.map_cons,List.sum_cons] at ih ⊢
    exact add_le_add (by gcongr) ih

theorem calc_primary (n : ℕ) (z t : ℝ) (v : List (ℕ × ℕ)) :
    calcSum n z t (primary v) = ((rate v t:ℂ)/4) • cord z 0 (ex n) := by
  induction v with
  | nil => simp [primary,rate]
  | cons e v ih =>
    rw [primary,List.map_cons,← primary,calc_cons,ih,rate,rate,List.map_cons,List.sum_cons]
    simp only [Layer.val,read_cons,read_nil,localNet,weave_cons,weave_nil,
      map_zero,show wrap n east = ex n from rfl,mul_one,add_zero,Int.cast_natCast,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,
      Complex.ofReal_natCast,smul_smul,← add_smul]
    congr 1; ring

theorem centre_primary (n : ℕ) (hz : 0 < z) (t : ℝ) (v : List (ℕ × ℕ)) :
    centre n z t (primary v) = -source z (rate v t) n := by
  rw [centre,calc_primary,copies_eq,source,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul,pull_cord hz,place_zero,place_ex,cord_seed hz (site_ne i b),deposit,
    smul_smul,← neg_smul,Complex.ofReal_div,Complex.ofReal_ofNat]
  congr 1; ring

theorem extra (n : ℕ) (hz : 0 < z) (t : ℝ) (v : List (ℕ × ℕ)) (A : Series) :
    centre n z t (full v A) + source z (rate v t) n = centre n z t A := by
  rw [full,centre,calc_append,map_add,← centre,centre_primary n hz]; unfold centre; abel

def sideFee (c : Chart) (D : ℕ) (A : Series) := billSum (firstSide c D A)
def bondFee (c : Chart) (D : ℕ) (A : Series) := billSum (centreBond c D A)

theorem control (hc : c.Fits n) (hr : Range z t D) (hv : covered c 0 A)
    (v : List (ℕ × ℕ)) {a b : ℝ} (ha : cash (sideFee c D A) ≤ a)
    (hb : cash (bondFee c D A) ≤ b) :
    Control z (rate v t) a b (centre n z t (full v A)) := by
  have hs := (form_valid hr n (outside east ∘ marked c 0) A).total_le
  have ht := (form_valid hr n (inside east ∘ marked c 0) A).total_le
  rw [← firstSide,firstSide_eq hc hr.pos hv] at hs
  rw [← centreBond,centreBond_eq hc hr.pos hv] at ht
  have h := centre_profile hr.pos n A t
  refine ⟨centre_iso hr.pos t n _,?_⟩
  intro i j hj
  rw [extra n hr.pos]
  refine ⟨?_,(h.2.2 i j hj).le.trans (ht.trans hb)⟩
  have h₁ := h.2.1 i
  rw [total_split j,total_split (ex n) (hit 0 _),h.2.2 i j hj] at h₁
  exact (add_right_cancel h₁).le.trans (hs.trans ha)

end Bilayer.Triplet.Cluster.Diagram
