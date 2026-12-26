module

public import Bilayer.Range.States

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

/-! # Conditioning the sign average on a finite list of coordinates -/

def assign (c : Chart P) (m : ℕ) (s : Site P) : Bool :=
  if h : ∃ i, c i = s then m.testBit h.choose.val else false

theorem assign_at (c : Chart P) (m : ℕ) (i : Pin) :
    assign c m (c i) = m.testBit i.val := by
  have he : ∃ j, c j = c i := ⟨i,rfl⟩
  rw [assign,dite_eq_left he,c.injective he.choose_spec]

def marked (c : Chart P) (l : List Pin) : Finset (Site P) :=
  l.toFinset.map c

theorem marked_at (c : Chart P) (l : List Pin) (i : Pin) :
    c i ∈ marked c l ↔ i ∈ l := by simp [marked]

theorem marked_iff (c : Chart P) (l : List Pin) (m : ℕ) (k : Config P) :
    (∀ i ∈ marked c l, k i = assign c m i) ↔ Agrees l (k ∘ c) m := by
  constructor
  · intro h i hi
    exact (assign_at c m i).symm.trans (h (c i) ((marked_at c l i).mpr hi)).symm
  · intro h s hs
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hs
    exact (h i (List.mem_toFinset.mp hi)).symm.trans (assign_at c m i).symm

def conditional (c : Chart P) (l : List Pin) (m : ℕ) (i : Site P) (b : Bool)
    (f : ℕ → Site P → Bool → ℂ) : ℂ :=
  if i ∈ marked c l ∧ b ≠ assign c m i then 0 else f m i b

theorem states_expand (c : Chart P) (l : List Pin) (hl : l.Nodup)
    (f : ℕ → Site P → Bool → ℂ) (a : Config P → ℂ)
    (h : ∀ k m, m ∈ states l → Agrees l (k ∘ c) m → a k = ∏ i, f m i (k i))
    (k : Config P) :
    a k = ((states l).map fun m => ∏ i, conditional c l m i (k i) f).sum := by
  calc
    a k = ((states l).map fun m => (if Agrees l (k ∘ c) m then (1:ℂ) else 0) * a k).sum := by
      rw [List.sum_map_mul_right,states_sum l (k ∘ c) hl,one_mul]
    _ = _ := by
      apply congrArg List.sum
      refine List.map_congr_left fun m hm => ?_
      by_cases he : Agrees l (k ∘ c) m
      · rw [ite_eq_left he,one_mul,h k m hm he]
        refine prod_congr rfl fun i _ => ?_
        have hn : ¬(i ∈ marked c l ∧ k i ≠ assign c m i) :=
          fun hu => hu.2 ((marked_iff c l m k).mpr he i hu.1)
        simp [conditional,hn]
      · rw [ite_eq_right he,zero_mul]
        rw [← marked_iff] at he
        push Not at he
        obtain ⟨i,hi,he⟩ := he
        exact (prod_eq_zero (mem_univ i) (by simp [conditional,hi,he])).symm

theorem list_sum_sum {ι : Type} [Fintype ι] (l : List ℕ) (f : ι → ℕ → ℂ) :
    ∑ k, (l.map (f k)).sum = (l.map (fun m => ∑ k, f k m)).sum := by
  induction l with
  | nil => simp
  | cons m t ih => simp [sum_add_distrib,ih]

def optionMean (c : Chart P) (l : List Pin) (f : ℕ → Site P → Bool → ℂ)
    (m : ℕ) (i : Site P) : ℂ :=
  if i ∈ marked c l then f m i (assign c m i) / 2 else (f m i false + f m i true) / 2

theorem conditional_mean (c : Chart P) (l : List Pin) (f : ℕ → Site P → Bool → ℂ)
    (m : ℕ) (i : Site P) :
    (∑ b, conditional c l m i b f) / 2 = optionMean c l f m i := by
  by_cases hi : i ∈ marked c l <;> cases h : assign c m i <;>
    simp [conditional,optionMean,hi,h,add_comm]

theorem average_cut (c : Chart P) (l : List Pin) (hl : l.Nodup)
    (a : Config P → ℂ) (f : ℕ → Site P → Bool → ℂ)
    (h : ∀ k m, m ∈ states l → Agrees l (k ∘ c) m → a k = ∏ i, f m i (k i)) :
    (Fintype.card (Config P) : ℂ)⁻¹ * ∑ k, a k =
      ((states l).map fun m => ∏ i, optionMean c l f m i).sum := by
  have e : (∑ k, a k) = ((states l).map fun m =>
      ∑ k : Config P, ∏ i, conditional c l m i (k i) f).sum :=
    (sum_congr rfl fun k _ => states_expand c l hl f a h k).trans
      (list_sum_sum _ (fun (k : Config P) m => ∏ i, conditional c l m i (k i) f))
  rw [e,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun m _ => ?_
  rw [← Fintype.prod_sum (κ:=fun _ : Site P => Bool)
    (fun i b => conditional c l m i b f)]
  simp only [← conditional_mean,prod_div_distrib,prod_const,card_univ]
  simp [Config,div_eq_mul_inv,mul_comm]

end Bilayer.Range
