module

public import Bilayer.Spin.Weights

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # The computed row sum for a tensor with any number of other indices -/

def code (D : Finset R) (k : Key R) := ∑ j ∈ D, chip (k j)

def weight (i : R) (D : Finset R) (k : Key R) : ℝ := wager (k i) (code D k)

omit [Fintype R] [DecidableEq R] in
theorem weight_pos (i : R) (D : Finset R) (k : Key R) : 0 < weight i D k := by
  unfold weight wager
  positivity

omit [Fintype R] in
theorem code_update (hi : i ∉ D) (hj : j ∈ D) (k : Key R) (a b : Color) :
    code D (writePair k i j a b) = code D k - chip (k j) + chip b := by
  have hij : j ≠ i := by rintro rfl; contradiction
  rw [code,code,← add_sum_erase _ _ hj,← add_sum_erase D (fun p => chip (k p)) hj,
    Nat.add_sub_cancel_left,add_comm _ (chip b)]
  simp only [writePair,ite_eq_right hij,↓reduceIte]
  refine congrArg (chip b + ·) (sum_congr rfl fun r hr => ?_)
  have hn : r ≠ i := by rintro rfl; exact hi (mem_erase.mp hr).2
  simp [hn,(mem_erase.mp hr).1]

theorem local_row (hi : i ∉ D) (hj : j ∈ D) (k : Key R) :
    ∑ l, ‖entry i j k l‖ * weight i D l = (row (k i) (k j) (code D k):ℝ) := by
  have hij : i ≠ j := by rintro rfl; contradiction
  let W := fun z : Color × Color => writePair k i j z.1 z.2
  have h₁ (z : Color × Color) : W z i = z.1 := by simp [W,writePair]
  have h₂ (z : Color × Color) : W z j = z.2 := by simp [W,writePair,hij.symm]
  have hin : Injective W := by
    intro z v hv
    exact Prod.ext ((h₁ z).symm.trans ((congrFun hv i).trans (h₁ v)))
      ((h₂ z).symm.trans ((congrFun hv j).trans (h₂ v)))
  have zero (l : Key R) (hl : l ∉ Set.range W) : ‖entry i j k l‖ * weight i D l = 0 := by
    have he : writePair k i j 0 0 ≠ writePair l i j 0 0 := by
      intro h
      apply hl
      refine ⟨(l i,l j),?_⟩
      funext r
      by_cases ha : r = i
      · simp [ha,h₁]
      by_cases hb : r = j
      · simp [hb,h₂]
      simpa [W,writePair,ha,hb] using congrFun h r
    simp [entry_formula hij,he]
  rw [← Fintype.sum_of_injective W hin (fun z => ‖entry i j k (W z)‖ * weight i D (W z)) _
    zero (fun _ => rfl),Fintype.sum_prod_type,row]
  push_cast
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have he : writePair k i j 0 0 = writePair (W (a,b)) i j 0 0 := by
    funext r
    simp [W,writePair]; split_ifs <;> rfl
  rw [entry_formula hij,ite_eq_left he,weight,h₁,h₂,code_update hi hj,Complex.norm_intCast]
  simp

end Bilayer.Triplet.Cluster.Spin
