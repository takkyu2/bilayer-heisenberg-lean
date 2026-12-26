module

public import Bilayer.Cluster.Count

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Independent signs of the three Cartesian triplets -/

def flipAt (a b : Color) : ℂ := if b = 0 then 1 else if b = a then -1 else 1
def signOf (a : Color) (k : Key R) := ∏ i, flipAt a (k i)

def reflect (a : Color) : Op R where
  toFun x := ⟨fun k => signOf a k * x k⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

def EvenColors (x : Poly R) := ∀ a, reflect a x = x

variable (c : Color) {i j : R}

@[simp] theorem flip_zero : flipAt c 0 = 1 := by simp [flipAt]

@[simp] theorem flip_sq (b : Color) : flipAt c b * flipAt c b = 1 := by
  unfold flipAt; split_ifs <;> norm_num

omit [DecidableEq R] in
@[simp] theorem sign_zero : signOf c (0 : Key R) = 1 := by simp [signOf]

omit [DecidableEq R] in
theorem reflect_apply (x : Poly R) (k : Key R) : reflect c x k = signOf c k * x k := rfl

omit [DecidableEq R] in
@[simp] theorem reflect_vac (x : Poly R) : reflect c x 0 = x 0 := by simp [reflect_apply]

omit [DecidableEq R] in
theorem reflect_ket (k : Key R) : reflect c (ket k) = signOf c k • ket k := by
  ext l
  by_cases h : l = k <;> simp [reflect_apply,h]

@[simp] theorem reflect_one : reflect c (1 : Poly R) = 1 := by
  simpa using reflect_ket c (0 : Key R)

omit [DecidableEq R] in
theorem signOf_mul {k l : Key R} (hd : Disjoint (occ k) (occ l)) :
    signOf c (k ⊔ l) = signOf c k * signOf c l := by
  unfold signOf
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hs : k i = 0 ∨ l i = 0 := by
    by_contra! hn
    exact disjoint_left.mp hd (mem_occ.mpr hn.1) (mem_occ.mpr hn.2)
  rcases hs with h|h <;> simp [Pi.sup_apply,h]

theorem reflect_mul (x y : Poly R) :
    reflect c (x*y) = reflect c x * reflect c y := by
  rw [mul_expand,map_sum,mul_expand (reflect c x)]
  refine sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : Disjoint (occ k) (occ l)
  · simp only [times,h,↓reduceIte,map_smul,reflect_ket,reflect_apply,signOf_mul c h,smul_smul]
    congr 1; ring
  simp [times,h]

theorem reflect_hit (i : R) (x : Poly R) : reflect c (hit i x) = hit i (reflect c x) := by
  ext k; simp only [reflect_apply,hit_apply,mul_ite,mul_zero]

theorem reflect_pow (x : Poly R) (n : ℕ) : reflect c (x^n) = (reflect c x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,reflect_mul,ih,pow_succ]

theorem reflect_activity (i : R) (x : Poly R) :
    reflect c (activity i x) = activity i (reflect c x) := by
  simp only [activity,reflect_mul,reflect_hit,reciprocal,map_sum,reflect_pow,map_sub,reflect_one]

theorem sign_split (h : i ≠ j) (k : Key R) :
    signOf c k = (∏ l ∈ (univ.erase i).erase j, flipAt c (k l)) * (flipAt c (k i) * flipAt c (k j)) := by
  unfold signOf
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ring

theorem sign_write (h : i ≠ j) (k : Key R) (a b : Color) :
    signOf c (writePair k i j a b) =
      (∏ l ∈ (univ.erase i).erase j, flipAt c (k l)) * (flipAt c a * flipAt c b) := by
  rw [sign_split c h]
  congr 1
  · refine prod_congr rfl fun l hl => ?_
    simp [writePair,(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]
  simp [writePair,h.symm]

theorem reflect_edge (h : i ≠ j) (x : Poly R) :
    reflect c (edge i j x) = edge i j (reflect c x) := by
  induction x using induction_on with
  | sum f h' => simp only [map_sum,h']
  | scale a z h' => simp only [map_smul,h']
  | basis k =>
    rw [reflect_ket,map_smul,edge_ket,edgeCol,map_smul,smul_comm (signOf c k),
      Finset.smul_sum,map_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum,Finset.smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul,reflect_ket,smul_comm,sign_write c h,sign_split c h]
    by_cases he : k i = k j
    · by_cases he' : a = b
      · rw [he,he',flip_sq,flip_sq]
      simp [coupling,he,he']
    simp only [coupling,he,↓reduceIte]
    split
    next hh => rw [hh.1,hh.2,mul_comm (flipAt c (k j)) (flipAt c (k i))]
    simp

theorem reflect_number (x : Poly R) : reflect c (number x) = number (reflect c x) := by
  simp only [number_eq,map_sum,reflect_hit]

omit [DecidableEq R] in
theorem reflect_tilt (z : ℝ) (x : Poly R) : reflect c (tilt z x) = tilt z (reflect c x) := by
  ext k
  simp only [reflect_apply,tilt_apply,mul_left_comm]

open Translation
variable {n : ℕ} {g t : ℝ}

theorem reflect_plane (x : BellVec n) : reflect c (inPlane n x) = inPlane n (reflect c x) := by
  simp only [inPlane,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,reflect_edge c (site_ne _ _)]

theorem even_scaled (z : ℝ) (n : ℕ) (ht : 0 ≤ t) : EvenColors (scaled z n t) := by
  intro a
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨u,hu⟩ := exists_ground (box n t⁻¹)
  have he := branch_equation (inv_pos.mpr h) (n:=n) (u:=u) hu
  rw [scaled,reflect_tilt]
  congr 1
  rw [← inv_inv t]
  refine branch_of_equation (inv_pos.mpr h) hu (by simp [branch_vac n ht]) ?_
  rw [Equation,← reflect_number,← reflect_plane,← map_smul,← map_add,he,map_smul]

theorem EvenColors.single {x : Poly R} (hx : EvenColors x) (i j : R) :
    EvenColors (single i j x) := by
  intro a
  rw [Triplet.single,away_eq,map_sub,reflect_hit,reflect_activity,hx a]

theorem EvenColors.slice {x : Poly R} (hx : EvenColors x) (M : Finset R) :
    EvenColors (slab M x) := by
  intro a
  have he : reflect a (slab M x) = slab M (reflect a x) := by
    ext k; simp only [reflect_apply,slab_apply,mul_ite,mul_zero]
  rw [he,hx a]

omit [DecidableEq R] in
theorem EvenColors.sign {x : Poly R} (hx : EvenColors x) {k : Key R} (hk : x k ≠ 0) :
    signOf c k = 1 := by
  apply mul_right_cancel₀ hk
  rw [← reflect_apply,hx c,one_mul]

end Bilayer.Triplet.Cluster
