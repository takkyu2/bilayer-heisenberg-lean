module

public import Bilayer.Triplet.Conjugate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-!
# Two-rung Bell matrix

The two spin indices on a rung are in sublattice order, so both in-plane
exchanges cross these indices. Each column with equal input colors couples
to all three other equal pairs. A column with two distinct colors only
interchanges them. The physical interaction is one half of this integer
matrix. The signs of the vacuum pair terms and the single hops reflect
the alternating order of the two spins.
-/

def bell (a : Color) (s t : Bool) : ℤ :=
  if a = 0 then (if s = t then 0 else if s then 1 else -1)
  else if a = 1 then (if s = t then if s then -1 else 1 else 0)
  else if a = 2 then (if s = t then 1 else 0)
  else if s = t then 0 else 1

def pol (a : Color) : ℤ := if a = 2 then -1 else 1

def moveSign (a b : Color) : ℤ := if a = 0 ∨ b = 0 then -1 else 1

def coupling (a b c d : Color) : ℤ :=
  if a = b then (if c = d ∧ a ≠ c then -pol a * pol c else 0)
  else if c = b ∧ d = a then moveSign a b else 0

theorem bell_rung (a : Color) (s t : Bool) :
    bell a s t + bell a t s = (if a = 0 then 0 else 2) * bell a s t := by
  revert a s t
  decide +kernel

theorem bell_dual (s t u v : Bool) :
    ∑ a : Color, bell a s t * bell a u v = if s = u ∧ t = v then 2 else 0 := by
  rw [Fin.sum_univ_four]
  revert s t u v
  decide +kernel

theorem bell_orth (a b : Color) :
    ∑ s : Bool, ∑ t : Bool, bell a s t * bell b s t = if a = b then 2 else 0 := by
  simp only [Fintype.sum_bool]
  revert a b
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem bell_edge (a b : Color) (s t u v : Bool) :
    bell a v t * bell b u s + bell a s u * bell b t v - bell a s t * bell b u v =
      ∑ c : Color, ∑ d : Color, coupling a b c d * (bell c s t * bell d u v) := by
  simp only [Fin.sum_univ_four]
  revert a b s t u v
  decide +kernel

theorem col_norm (a b : Color) :
    (∑ c : Color, ∑ d : Color, |coupling a b c d|) = if a = b then 3 else 1 := by
  simp only [Fin.sum_univ_four]
  revert a b
  decide +kernel

def writePair (k : Key R) (i j : R) (a b : Color) : Key R :=
  fun r => if r = i then a else if r = j then b else k r

def edgeCol (i j : R) (k : Key R) : Poly R :=
  (2 : ℂ)⁻¹ • ∑ a, ∑ b, (coupling (k i) (k j) a b : ℂ) • ket (writePair k i j a b)

def lift (f : Key R → Poly R) : Op R where
  toFun x := ∑ k, x k • f k
  map_add' x y := by simp only [add_apply, add_smul, sum_add_distrib]
  map_smul' z x := by simp only [smul_apply, RingHom.id_apply, smul_sum, smul_smul]

@[simp] theorem lift_ket (f : Key R → Poly R) (k : Key R) : lift f (ket k) = f k := by
  change ∑ l, ket k l • f l = _
  simp [ite_smul]

def edge (i j : R) := lift (edgeCol i j)

@[simp] theorem edge_ket (i j : R) (k : Key R) : edge i j (ket k) = edgeCol i j k :=
  lift_ket _ _

theorem col_bound (i j : R) (k : Key R) : total (edgeCol i j k) ≤ 3/2 := by
  have hn : ∑ c : Color, ∑ d : Color, |coupling (k i) (k j) c d| ≤ 3 := by
    rw [col_norm]; split <;> norm_num
  have hn' : ∑ c : Color, ∑ d : Color, |(coupling (k i) (k j) c d : ℝ)| ≤ 3 := by
    exact_mod_cast hn
  rw [edgeCol,total_smul,norm_inv,Complex.norm_ofNat,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((total_sum _ _).trans (le_trans ?_ hn')) (by norm_num)
  exact sum_le_sum fun c _ => (total_sum _ _).trans
    (sum_le_sum fun d _ => by simp [Complex.norm_intCast])

theorem edge_bound (i j : R) (x : Poly R) : total (edge i j x) ≤ 3/2 * total x :=
  total_op (fun k => by rw [edge_ket]; exact col_bound _ _ _) _

theorem disjoint_write {i j : R} {k : Key R} (hi : k i = 0) (hj : k j = 0)
    (l : Key R) (a b : Color) :
    Disjoint (occ k) (occ (writePair l i j a b)) ↔ Disjoint (occ k) (occ l) := by
  rw [disjoint_left, disjoint_left]
  have he {r : R} (hr : r ∈ occ k) : writePair l i j a b r = l r := by
    have h := mem_occ.mp hr
    exact (ite_eq_right (by rintro rfl; exact h hi : r ≠ i)).trans
      (ite_eq_right (by rintro rfl; exact h hj : r ≠ j))
  constructor
  · exact fun h r hr hl => h hr (mem_occ.mpr (by rw [he hr]; exact mem_occ.mp hl))
  · exact fun h r hr hl => h hr (mem_occ.mpr (by rw [← he hr]; exact mem_occ.mp hl))

omit [Fintype R] in
theorem join_write {i j : R} {k : Key R} (hi : k i = 0) (hj : k j = 0)
    (l : Key R) (a b : Color) :
    k ⊔ writePair l i j a b = writePair (k ⊔ l) i j a b := by
  funext r
  by_cases h : r = i
  · subst r
    simp [writePair,hi]
  by_cases h' : r = j
  · subst r
    simp [writePair,h,hj]
  · simp [writePair,h,h']

theorem edge_mul_ket {i j : R} {k : Key R} (hi : k i = 0) (hj : k j = 0) (l : Key R) :
    edge i j (ket k * ket l) = ket k * edge i j (ket l) := by
  have h₁ : (k ⊔ l) i = l i := by simp [hi]
  have h₂ : (k ⊔ l) j = l j := by simp [hj]
  by_cases h : Disjoint (occ k) (occ l) <;>
    simp only [ket_mul, h, ↓reduceIte, map_zero, edge_ket, edgeCol, mul_smul_comm, mul_sum,
      h₁, h₂, disjoint_write hi hj, join_write hi hj, smul_zero, sum_const_zero]

theorem edge_onPair (i j : R) : OnPair i j (edge i j) := by
  intro x y hi hj
  have he (k : Key R) (hx : x k ≠ 0) : k i = 0 ∧ k j = 0 := by
    have aux (r : R) (h : hit r x = 0) : k r = 0 := by
      by_contra hr
      have ht : hit r x k = 0 := by rw [h]; rfl
      exact hx ((ite_eq_left (mem_occ.mpr hr)).symm.trans ht)
    exact ⟨aux i hi,aux j hj⟩
  rw [← expand x, Finset.sum_mul, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : x k = 0
  · simp [h]
  obtain ⟨h₁,h₂⟩ := he k h
  rw [smul_mul_assoc,map_smul,smul_mul_assoc]
  congr 1
  rw [← expand y, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  exact sum_congr rfl fun l _ => by rw [mul_smul_comm, map_smul, edge_mul_ket h₁ h₂,
    map_smul, mul_smul_comm]

end Bilayer.Triplet
