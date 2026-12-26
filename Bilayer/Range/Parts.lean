module

public import Bilayer.Range.Side

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

variable {G : Network P} {l t : List Pin} {b : Bool} {m m' : ℕ}

def freeField (c : Chart P) (G : Network P) (l : List Pin) (y m : ℕ) (j : Site P) :=
  (tick c y j false * field c G (marked c l) m j false +
   tick c y j true * field c G (marked c l) m j true)/2

def half (c : Chart P) (G : Network P) (b : Bool) (l t : List Pin) (y m : ℕ) (j : Site P) : ℂ :=
  if j ∈ marked c l then tick c y j (assign c m j) / 2
  else if j.2 ≠ b ∧ j ∉ marked c t then freeField c G l y m j else 1

def part (c : Chart P) (G : Network P) (b : Bool) (l t : List Pin) (y : ℕ) : ℂ :=
  ((states l).map fun m => ∏ j, half c G b l t y m j).sum

theorem merge_in (hl : Tint c l b) (ht : Tint c t (!b)) (hm : m' ∈ states t)
    {j : Site P} (hj : j ∈ marked c l) :
    optionMean c (l++t) (factors c G (l++t) y) (m ^^^ m') j =
      half c G b l t y m j * half c G (!b) t l y m' j := by
  have hn : j ∉ marked c t := disjoint_left.mp (hl.separate ht) hj
  have he : j ∈ marked c (l++t) := by rw [marked_append]; exact mem_union_left _ hj
  simp [optionMean,half,factors,he,hj,hn,merge_at hl ht hm hj]

theorem merge_out (hs : Symmetric G) (hl : Tint c l b) (ht : Tint c t (!b))
    (hm : m' ∈ states t) {j : Site P} (hj : j ∉ marked c (l++t)) (hb : j.2 ≠ b) :
    optionMean c (l++t) (factors c G (l++t) y) (m ^^^ m') j =
      half c G b l t y m j * half c G (!b) t l y m' j := by
  have he : j ∉ marked c l ∧ j ∉ marked c t := by
    simpa only [marked_append,mem_union,not_or] using hj
  have e : j.2 = !b := by revert hb; cases b <;> cases j.2 <;> simp
  simp only [optionMean,factors,ite_eq_right hj,field_merge hs hl ht hm hb,half,ite_eq_right he.1,
    ite_eq_right he.2,ite_eq_left (And.intro hb he.2),freeField]
  simp [e]

theorem merge_half (hs : Symmetric G) (hl : Tint c l false) (ht : Tint c t true)
    (hm : m ∈ states l) (hn : m' ∈ states t) (j : Site P) :
    optionMean c (l++t) (factors c G (l++t) y) (m ^^^ m') j =
      half c G false l t y m j * half c G true t l y m' j := by
  have hs' : marked c (l++t) = marked c (t++l) := by rw [marked_append,marked_append,union_comm]
  have sw : optionMean c (l++t) (factors c G (l++t) y) (m ^^^ m') j =
      optionMean c (t++l) (factors c G (t++l) y) (m' ^^^ m) j := by
    simp only [optionMean,factors,hs',Nat.xor_comm m m']
  by_cases h : j ∈ marked c (l++t)
  · rw [marked_append,mem_union] at h
    rcases h with h|h
    · exact merge_in hl ht hn h
    rw [sw,mul_comm]
    exact merge_in ht hl hm h
  by_cases hj : j.2 = false
  · rw [sw,mul_comm]
    rw [hs'] at h
    exact merge_out hs ht hl hm h (by simp [hj])
  exact merge_out hs hl ht hn h hj

theorem Masked.parts (hs : Symmetric G) (h : Masked c x y r A)
    (hl : Tint c l false) (ht : Tint c t true) (hd : (l++t).Nodup)
    (hf : Flipped c x y (l++t)) :
    avg (trial (envelope G)) A = r * (part c G false l t y * part c G true t l y).re := by
  rw [h.eval hs hd hf,states_append,part,part]
  apply congrArg (fun v : ℂ => r * v.re)
  refine sum_blocks _ _ _ _ _ fun m hm m' hm' => ?_
  simp only [merge_half hs hl ht hm hm',prod_mul_distrib]

end Bilayer.Range
