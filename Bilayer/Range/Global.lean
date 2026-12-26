module

public import Bilayer.Range.Slice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Real-space formula for the observable before the outer sweep -/

def tick (c : Chart P) (y : ℕ) (s : Site P) (b : Bool) : ℂ :=
  if assign c y s then phase s.2 * pm b else 1

theorem charge_eq (c : Chart P) (y : ℕ) (k : Config P) :
    charge c y k = ∏ i, tick c y i (k i) := by
  have h : (∏ i ∈ univ.map c, tick c y i (k i)) = charge c y k := by
    rw [prod_map]
    simp only [charge,tick,assign_at]
  rw [← h]
  apply prod_subset (subset_univ _)
  intro i _ h
  have he : ¬∃ j, c j = i := by simpa using h
  simp [tick,assign,dite_eq_right he]

def Flipped (c : Chart P) (x y : ℕ) (l : List Pin) : Prop :=
  ∀ i, i ∈ l ↔ (x.testBit i.val ^^ ((!(c i).2) && y.testBit i.val)) = true

theorem shifted_turn {l : List Pin} (h : Flipped c x y l) (k : Config P) :
    shifted c x y k = turn (marked c l) k := by
  funext i
  by_cases he : ∃ j, c j = i
  · obtain ⟨j,rfl⟩ := he
    simp only [shifted_at,turn,marked_at,h j,Bool.xor_assoc]
    cases k (c j) <;> cases (x.testBit j.val ^^ ((!(c j).2) && y.testBit j.val)) <;> simp
  have hi : i ∉ marked c l :=
    fun h => he (by obtain ⟨j,_,h⟩ := mem_map.mp h; exact ⟨j,h⟩)
  rw [shifted_off _ _ _ _ _ he,turn,ite_eq_right hi]

def field (c : Chart P) (G : Network P) (s : Finset (Site P)) (m : ℕ)
    (j : Site P) (b : Bool) : ℂ :=
  ∏ i ∈ s, doubled (G i j) (assign c m i ^^ b)

def factors (c : Chart P) (G : Network P) (l : List Pin) (y m : ℕ) (j : Site P)
    (b : Bool) : ℂ :=
  tick c y j b * if j ∈ marked c l then 1 else field c G (marked c l) m j b

theorem assemble {G : Network P} (hs : Symmetric G) {l : List Pin}
    (h : Flipped c x y l) (k : Config P) (m : ℕ) (ha : Agrees l (k ∘ c) m) :
    envelope G k * (charge c y k * conj (envelope G (shifted c x y k))) =
      ∏ i, factors c G l y m i (k i) := by
  rw [mul_left_comm,shifted_turn h,charge_eq,envelope_product hs]
  simp only [factors,prod_mul_distrib]
  congr 1
  have e : (marked c l)ᶜ = univ.filter (fun j => j ∉ marked c l) := by ext; simp
  rw [e,prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ marked c l
  · simp [hj]
  simp only [hj,not_false_eq_true,ite_false,ite_true,field]
  exact prod_congr rfl fun i hi => by rw [(marked_iff _ _ _ _).mpr ha i hi]

theorem Masked.eval {G : Network P} (hs : Symmetric G) {l : List Pin}
    (h : Masked c x y r A) (hl : l.Nodup) (hf : Flipped c x y l) :
    avg (trial (envelope G)) A =
      r * (((states l).map fun m =>
        ∏ j, optionMean c l (factors c G l y) m j).sum).re := by
  have ht := average_cut c l hl _ _ (fun k m _ ha => assemble hs hf k m ha)
  rw [avg,prodR,trial_avg _ _ h.move,← ht,← Complex.re_ofReal_mul]
  congr 1
  rw [mul_left_comm (r:ℂ),mul_sum (univ : Finset (Config P)) _ (r:ℂ)]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Bilayer.Range
