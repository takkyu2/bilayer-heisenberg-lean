module

public import Bilayer.Slices.Votes
public import Bilayer.Overlap.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

/-! Equality through order j is an equality of filtered lists, prior
to generating the products of their individual rows. -/

def Agree (j : ℕ) (A B : Plan) : Prop := cap j A = cap j B

theorem self (j : ℕ) (V : Plan) : Agree j V V := rfl

theorem Agree.append (h : Agree j A B) (k : Agree j C D) : Agree j (A++C) (B++D) := by
  unfold Agree cap at *
  rw [List.filter_append,List.filter_append,h,k]

theorem filter_flat (f : Item → Plan) (hf : ∀ a b, b ∈ f a → a.deg ≤ b.deg)
    (A : Plan) (j : ℕ) :
    cap j (A.flatMap f) = cap j ((cap j A).flatMap f) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change cap j (f a ++ A.flatMap f) = _
    have h₀ : cap j (a::A) = if Nat.ble a.deg j then a :: cap j A else cap j A :=
      List.filter_cons
    rw [h₀]
    split
    · rw [List.flatMap_cons]
      unfold cap at *
      rw [List.filter_append,List.filter_append,ih]
    next ha =>
      have he : cap j (f a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp only [Nat.ble_eq]
        simp only [Nat.ble_eq] at ha
        exact fun hh => ha ((hf a b hb).trans hh)
      unfold cap at *
      rw [List.filter_append,he,List.nil_append,ih]

theorem Agree.flat (h : Agree j A B) {f : Item → Plan}
    (hf : ∀ a b, b ∈ f a → a.deg ≤ b.deg) :
    Agree j (A.flatMap f) (B.flatMap f) := by
  unfold Agree at *
  rw [filter_flat f hf A,filter_flat f hf B,h]

theorem Agree.map (h : Agree j A B) {f : Item → Item}
    (hf : ∀ a, a.deg ≤ (f a).deg) : Agree j (A.map f) (B.map f) := by
  have hx (V : Plan) : V.flatMap (fun a => [f a]) = V.map f := by
    induction V <;> simp [*]
  simpa only [hx] using h.flat (f:=fun a => [f a]) (by
    intro a b hb
    rw [List.mem_singleton.mp hb]
    exact hf a)

end Bilayer.Triplet.Cluster.Diagram.Preserve
