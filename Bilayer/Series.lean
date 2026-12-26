module

public import Bilayer.Model

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Pauli/Cover.lean (Apache-2.0). -/


/-!
# Connected covers for weighted spin graphs

Bonds carry distinct indices even on very small tori. When a commutator
touches an old site, adjoining the other endpoint exposes at most four fresh
bonds. The *cover*, which may be strictly larger than a word's support, is
what remains connected.
-/


open Finset

namespace Bilayer.Pauli


variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Each index specifies an undirected bond by naming its endpoints. -/
structure Bonds (V E : Type) where
  src : E → V
  dst : E → V
  coeff : E → ℝ
  distinct : ∀ e, src e ≠ dst e

namespace Bonds

variable (g : Bonds V E)

def star (i : V) : Finset E :=
  univ.filter (fun e => g.src e = i ∨ g.dst e = i)

omit [DecidableEq E] in
@[simp] theorem mem_star {i : V} {e : E} :
    e ∈ g.star i ↔ g.src e = i ∨ g.dst e = i := by
  simp [star]

def incident (S : Finset V) : Finset E := S.biUnion g.star

@[simp] theorem mem_incident {S : Finset V} {e : E} :
    e ∈ g.incident S ↔ g.src e ∈ S ∨ g.dst e ∈ S := by
  simp only [incident, mem_biUnion, mem_star]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl (h.symm ▸ hi)
    · exact Or.inr (h.symm ▸ hi)
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

def DegreeFive : Prop := ∀ i, (g.star i).card ≤ 5

/-- Growth records a connected set containing the initial vertex. A bond
whose endpoints are both present is allowed to leave the cover unchanged. -/
inductive Growth (root : V) : ℕ → Finset V → Prop
  | start : Growth root 0 {root}
  | add {n : ℕ} {S : Finset V} (e : E) (old : Growth root n S)
      (touch : e ∈ g.incident S) :
      Growth root (n+1) (insert (g.src e) (insert (g.dst e) S))

private theorem insert_bound (h : g.DegreeFive) {S : Finset V} {e : E} {i : V}
    (he : e ∈ g.incident S) (hi : e ∈ g.star i) :
    (g.incident (insert i S)).card ≤ (g.incident S).card + 4 := by
  have ha : 1 ≤ (g.star i ∩ g.incident S).card :=
    one_le_card.mpr ⟨_, mem_inter.mpr ⟨hi, he⟩⟩
  have hb := card_union_add_card_inter (g.star i) (g.incident S)
  have hc := h i
  rw [show g.incident (insert i S) = g.star i ∪ g.incident S from biUnion_insert]
  omega

theorem growth_bounds (h : g.DegreeFive) {root : V} {n : ℕ} {S : Finset V}
    (hs : g.Growth root n S) :
    S.card ≤ n+1 ∧ (g.incident S).card ≤ 4*n+5 := by
  induction hs with
  | start =>
    simpa [incident] using h root
  | @add n S e _ touch ih =>
    rcases (g.mem_incident.mp touch) with he | he
    · rw [insert_comm, insert_eq_of_mem he]
      have ha := card_insert_le (g.dst e) S
      have hb := g.insert_bound h touch (i := g.dst e) (by simp)
      omega
    · rw [insert_eq_of_mem he]
      have ha := card_insert_le (g.src e) S
      have hb := g.insert_bound h touch (i := g.src e) (by simp)
      omega

end Bonds

open Classical

/-- There is one bond of each of the five directions out of each A site. -/
def torus (P : Period) : Bonds (Site P) (Cells P × Fin 5) where
  src e := (e.1, false)
  dst e := (e.1 - q P (step P e.2), true)
  coeff e := P.w e.2
  distinct e := by simp

theorem torus_degreeFive (P : Period) : (torus P).DegreeFive := by
  intro i
  suffices ((torus P).star i).card ≤ (univ : Finset (Fin 5)).card by simpa
  refine card_le_card_of_injOn Prod.snd (by intro e _; simp) ?_
  rcases i with ⟨r, b⟩
  rintro ⟨s, a⟩ he ⟨t, d⟩ hf h
  change a = d at h
  subst d
  cases b <;> simp [Bonds.star, torus] at he hf ⊢
  · exact he.trans hf.symm
  · exact sub_left_injective (he.trans hf.symm)

end Bilayer.Pauli

/- Adapted for weighted bilayers from HoneycombLean/Pauli/Series.lean (Apache-2.0). -/


/-!
# Exact Pauli coefficients and a uniform tail bound

We use the real ordered basis `X^x Z^z`. The physical Y is iXZ, so its
two-site coupling has a minus sign. The single-site Y seed omits i, which
does not affect the absolute coefficient sum.
-/


open Finset

namespace Bilayer.Pauli


abbrev Letter := Bool × Bool
abbrev StringOp (V : Type) := V → Letter
abbrev Expansion (V : Type) := StringOp V → ℝ

def unitLetter : Letter := (false, false)
def axis : Fin 3 → Letter := ![(true,false), (true,true), (false,true)]
def coupling (a : Fin 3) : ℤ := if a = 1 then -1 else 1
def sign (b : Bool) : ℤ := if b then -1 else 1
def crossSign (a b : Letter) : ℤ := sign (a.2 && b.1)
def combine (a b : Letter) : Letter := (xor a.1 b.1, xor a.2 b.2)

/-- Integer contribution to the commutator with twice the Hamiltonian. -/
def kick (a : Fin 3) (u v : Letter) : ℤ :=
  let l := crossSign (axis a) u * crossSign (axis a) v
  let r := crossSign u (axis a) * crossSign v (axis a)
  if l = r then 0 else coupling a * l

theorem kick_twice (a : Fin 3) (u v : Letter) :
    2 * kick a u v = coupling a * (crossSign (axis a) u * crossSign (axis a) v -
      crossSign u (axis a) * crossSign v (axis a)) := by
  revert a u v
  decide +kernel

@[simp] theorem kick_empty (a : Fin 3) : kick a unitLetter unitLetter = 0 := by
  revert a
  decide +kernel

theorem kick_bound (u v : Letter) : ∑ a : Fin 3, |kick a u v| ≤ 2 := by
  rw [Fin.sum_univ_three]
  revert u v
  decide +kernel

variable {V E : Type}

def multiply (u v : StringOp V) : StringOp V := fun i => combine (u i) (v i)

def Supported (w : StringOp V) (S : Finset V) : Prop :=
  ∀ i, i ∉ S → w i = unitLetter

variable [DecidableEq V]

def seed (r : V) (a : Fin 3) : StringOp V :=
  fun i => if i = r then axis a else unitLetter

namespace Bonds

variable (g : Bonds V E)

def pair (e : E) (a : Fin 3) : StringOp V :=
  fun i => if i = g.src e ∨ i = g.dst e then axis a else unitLetter

def weight (w : StringOp V) (e : E) (a : Fin 3) : ℝ :=
  g.coeff e * kick a (w (g.src e)) (w (g.dst e))

variable [Fintype V] [Fintype E]

/-- The next weighted table is formed by adding all contributions to each
output word, with their signs, before taking any absolute values. -/
def advance (p : Expansion V) : Expansion V := fun y =>
  ∑ w, ∑ e, ∑ a, if multiply (g.pair e a) w = y then p w * g.weight w e a else 0

def table (r : V) (a : Fin 3) : ℕ → Expansion V
  | 0 => fun w => if seed r a = w then 1 else 0
  | n+1 => g.advance (table r a n)

variable [DecidableEq E]

omit [Fintype V] in
theorem weight_vanish {S : Finset V} {w : StringOp V} (hw : Supported w S)
    {e : E} (he : e ∉ g.incident S) (a : Fin 3) : g.weight w e a = 0 := by
  simp only [mem_incident, not_or] at he
  rw [weight, hw _ he.1, hw _ he.2, kick_empty, Int.cast_zero, mul_zero]

/-- Every surviving word has a history giving a connected cover. -/
theorem support_growth (r : V) (a : Fin 3) {n : ℕ} {w : StringOp V}
    (hw : g.table r a n w ≠ 0) :
    ∃ S, g.Growth r n S ∧ Supported w S := by
  induction n generalizing w with
  | zero =>
    simp only [table, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
    subst w
    exact ⟨_, .start, fun i hi => ite_eq_right (by simpa using hi)⟩
  | succ n ih =>
    rw [table, advance] at hw
    obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero hw
    obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hu
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero he
    split at hb
    next h =>
      subst w
      obtain ⟨S, hg, hs⟩ := ih (left_ne_zero_of_mul hb)
      have ht : e ∈ g.incident S := by
        by_contra hn
        exact right_ne_zero_of_mul hb (g.weight_vanish hs hn b)
      refine ⟨_, .add e hg ht, ?_⟩
      intro i hi
      simp only [mem_insert, not_or] at hi
      simp [multiply, pair, hs i hi.2.2, hi.1, hi.2.1, combine, unitLetter]
    next => exact False.elim (hb rfl)

omit [Fintype V] in
theorem weight_bound (h : g.DegreeFive) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ e, |g.coeff e| ≤ K)
    {r : V} {n : ℕ} {S : Finset V}
    (hg : g.Growth r n S) {w : StringOp V} (hs : Supported w S) :
    ∑ e, ∑ a, |g.weight w e a| ≤ K * 2 * (4 * (n : ℝ) + 5) := by
  calc
    _ = ∑ e ∈ g.incident S, ∑ a, |g.weight w e a| := by
      symm
      exact sum_subset (subset_univ _) fun e _ he => by simp [g.weight_vanish hs he]
    _ ≤ ∑ _e ∈ g.incident S, K * 2 := by
      refine sum_le_sum fun e _ => ?_
      simp only [weight, abs_mul, ← mul_sum]
      exact mul_le_mul (hb e) (by exact_mod_cast kick_bound (w (g.src e)) (w (g.dst e)))
        (sum_nonneg fun _ _ => abs_nonneg _) hK
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (g.growth_bounds h hg).2) (by positivity)

end Bonds

variable [Fintype V] [Fintype E]

def l1 (p : Expansion V) : ℝ := ∑ w, |p w|

theorem l1_nonneg (p : Expansion V) : 0 ≤ l1 p := sum_nonneg fun _ _ => abs_nonneg _

namespace Bonds

variable (g : Bonds V E)

theorem advance_bound (p : Expansion V) :
    l1 (g.advance p) ≤ ∑ w, |p w| * ∑ e, ∑ a, |g.weight w e a| := by
  calc
    _ ≤ ∑ y, ∑ w, ∑ e, ∑ a,
        |if multiply (g.pair e a) w = y then p w * g.weight w e a else 0| := by
      refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun e _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp [apply_ite (abs : ℝ → ℝ), abs_mul]

variable [DecidableEq E]

theorem table_bound (h : g.DegreeFive) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ e, |g.coeff e| ≤ K)
    (r : V) (a : Fin 3) (n : ℕ) :
    l1 (g.table r a (n+1)) ≤ K * 2 * (4 * (n : ℝ) + 5) * l1 (g.table r a n) := by
  rw [table]
  conv_rhs => rw [mul_comm, l1, sum_mul]
  refine (g.advance_bound _).trans (sum_le_sum fun w _ => ?_)
  by_cases hw : g.table r a n w = 0
  · simp [hw]
  obtain ⟨_, hg, hs⟩ := g.support_growth r a hw
  exact mul_le_mul_of_nonneg_left (g.weight_bound h hK hb hg hs) (abs_nonneg _)

end Bonds
end Bilayer.Pauli
