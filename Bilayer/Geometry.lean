module

public import Bilayer.Singlet
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
# Even tori, physical layers and a primitive cell for a single layer
The physical site (r,ℓ) has sublattice label (r₁+r₂ mod 2) xor ℓ.
A positive-direction sum on a two-torus gives the same pair twice.
All four in-plane weights are therefore halved only at side two.
-/

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer

def side (n : ℕ) := 2 * (n+1)
instance (n : ℕ) : NeZero (side n) := ⟨by unfold side; omega⟩

abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Rung (n : ℕ) := Coord n × Coord n

def wrap (n : ℕ) : Cell →+ Rung n where
  toFun r := (r.1, r.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem wrap_onto (n : ℕ) : Function.Surjective (wrap n) := by
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  exact ⟨(i,j), rfl⟩

def ex (n : ℕ) : Rung n := wrap n (1,0)
def ey (n : ℕ) : Rung n := wrap n (0,1)

def cost (n : ℕ) : ℝ := if n = 0 then 1/2 else 1

theorem cost_pos (n : ℕ) : 0 < cost n := by unfold cost; split <;> norm_num

/-- The only physical graph. The extension for negative g is unused. -/
def box (n : ℕ) (g : ℝ) : Period where
  G := Rung n
  projection := wrap n
  onto := wrap_onto n
  mono := false
  w := fun d => if d = 0 then max g 0 else cost n
  nn := fun d => by split; exact le_max_right _ _; exact (cost_pos n).le

theorem box_active (n : ℕ) {g : ℝ} (hg : 0 < g) : Active (box n g) := by
  constructor
  intro d _
  change 0 < if d = 0 then max g 0 else cost n
  split
  · exact hg.trans_le (le_max_left _ _)
  · exact cost_pos n

theorem card_rungs (n : ℕ) : Fintype.card (Rung n) = side n ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem card_sites (n : ℕ) (g : ℝ) :
    Fintype.card (Site (box n g)) = 2 * side n ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  exact congrArg (2 * ·) (card_rungs n)

theorem box_large {n k : ℕ} (g : ℝ) (hk : k < side n) : Large (box n g) k := by
  intro v hv hw h
  have small (x : ℤ) (hx : |x| ≤ (k : ℤ)) (he : (x : Coord n) = 0) : x = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x (side n)).mp he) (by
        rw [Int.natAbs_natCast]
        have ha : (x.natAbs : ℤ) ≤ (k : ℤ) := by simpa using hx
        omega)
  change wrap n v = 0 at h
  exact Prod.ext (small _ hv (congrArg Prod.fst h)) (small _ hw (congrArg Prod.snd h))

def modTwo (n : ℕ) : Coord n →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ side n from ⟨n+1,rfl⟩) _

def tone (n : ℕ) : Rung n →+ ZMod 2 where
  toFun r := modTwo n (r.1 + r.2)
  map_zero' := by simp
  map_add' := by intros; simp; abel

@[simp] theorem tone_wrap (n : ℕ) (r : Cell) :
    tone n (wrap n r) = ((r.1 + r.2 : ℤ) : ZMod 2) := by simp [tone, wrap]

@[simp] theorem tone_ex (n : ℕ) : tone n (ex n) = 1 := by simp [ex]
@[simp] theorem tone_ey (n : ℕ) : tone n (ey n) = 1 := by simp [ey]

def shade {n : ℕ} (r : Rung n) : Bool := decide (tone n r ≠ 0)

def layerSite (n : ℕ) (g : ℝ) : Rung n × Bool ≃ Site (box n g) where
  toFun i := (i.1, shade i.1 ^^ i.2)
  invFun i := (i.1, shade (n := n) i.1 ^^ i.2)
  left_inv i := by simp
  right_inv i := by simp

theorem shade_wrap (n : ℕ) (r : Cell) :
    shade (wrap n r) = decide (Odd (r.1 + r.2)) := by
  apply decide_eq_decide.mpr
  rw [tone_wrap, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Nat.cast_ofNat, ← even_iff_two_dvd] using
    (Int.not_even_iff_odd (n := r.1+r.2))

def sublatticeSign (b : Bool) : ℝ := if b then -1 else 1

theorem physical_sign (n : ℕ) (g : ℝ) (r : Cell) (ℓ : Bool) :
    sublatticeSign (layerSite n g (wrap n r, ℓ)).2 =
      (-1 : ℝ) ^ (r.1 + r.2 + (if ℓ then 1 else 0) : ℤ) := by
  change sublatticeSign (shade (wrap n r) ^^ ℓ) = _
  have hz : (-1 : ℝ) ≠ 0 := by norm_num
  rw [shade_wrap, zpow_add₀ hz]
  rcases Int.even_or_odd (r.1+r.2) with h|h
  · cases ℓ <;> simp [sublatticeSign, h.neg_one_zpow, Int.not_odd_iff_even.mpr h]
  · cases ℓ <;> simp [sublatticeSign, h.neg_one_zpow, h]

abbrev Black (n : ℕ) := (tone n).ker

def diag (n : ℕ) : Cell →+ Black n where
  toFun r := ⟨wrap n (r.1+r.2,r.1-r.2), by
    rw [AddMonoidHom.mem_ker,tone_wrap]
    simp only [show r.1 + r.2 + (r.1 - r.2) = 2 * r.1 by ring]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp⟩
  map_zero' := by apply Subtype.ext; simp [wrap]
  map_add' := by
    intro x y
    apply Subtype.ext
    change wrap n _ = wrap n _ + wrap n _
    rw [← map_add]
    congr 1
    ext <;> simp <;> abel

theorem diag_onto (n : ℕ) : Function.Surjective (diag n) := by
  rintro ⟨x,hx⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := wrap_onto n x
  rw [AddMonoidHom.mem_ker, tone_wrap, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  change (2 : ℤ) ∣ i+j at hx
  obtain ⟨k,hk⟩ := hx
  refine ⟨(k,i-k), Subtype.ext ?_⟩
  change wrap n (k+(i-k),k-(i-k)) = wrap n (i,j)
  rw [show k + (i-k) = i by omega, show k-(i-k) = j by omega]

def plane (n : ℕ) : Period where
  G := Black n
  projection := diag n
  onto := diag_onto n
  mono := true
  w := fun d => if d = 4 then 0 else cost n
  nn := fun d => by split; exact le_rfl; exact (cost_pos n).le

instance plane_active (n : ℕ) : Active (plane n) where
  first d hd := by
    change 0 < if d = 4 then 0 else cost n
    rw [ite_eq_right (show d ≠ 4 by omega)]
    exact cost_pos n

variable {n : ℕ}

def offset (n : ℕ) (b : Bool) : Rung n := if b then ex n else 0

def planePos (n : ℕ) (i : Site (plane n)) : Rung n :=
  (show Black n from i.1).val + offset n i.2

theorem tone_plane (i : Site (plane n)) : tone n (planePos n i) = if i.2 then 1 else 0 := by
  have h : tone n (show Black n from i.1).val = 0 := (show Black n from i.1).property
  rw [planePos, map_add, h, zero_add]
  cases i.2 <;> simp [offset]

theorem shade_plane (i : Site (plane n)) : shade (planePos n i) = i.2 := by
  rw [shade,tone_plane]; cases i.2 <;> simp

theorem bij_planePos (n : ℕ) : Function.Bijective (planePos n) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    have h := congrArg shade e
    rw [shade_plane,shade_plane] at h
    change b = d at h
    subst d
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  · intro r
    have h : tone n (r - offset n (shade r)) = 0 := by
      rw [map_sub, offset]
      by_cases hr : tone n r = 0
      · simp [shade, hr]
      have ht : tone n r = 1 := by
        have ha : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact ha _ hr
      simp [shade, ht]
    exact ⟨(⟨r - offset n (shade r),h⟩,shade r), sub_add_cancel _ _⟩

def planeEquiv (n : ℕ) := Equiv.ofBijective (planePos n) (bij_planePos n)

def twoPlanes (n : ℕ) : Site (plane n) × Bool ≃ Site (box n 0) :=
  (Equiv.prodCongr (planeEquiv n) (Equiv.refl Bool)).trans (layerSite n 0)

theorem twoPlanes_apply (i : Site (plane n)) (ℓ : Bool) :
    twoPlanes n (i,ℓ) = (planePos n i, i.2 ^^ ℓ) := by
  change (planePos n i, shade (planePos n i) ^^ ℓ) = _
  rw [shade_plane]

end Bilayer
