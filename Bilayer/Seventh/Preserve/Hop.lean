module

public import Bilayer.Seventh.Preserve.Fresh

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

theorem cap_agree (j : ℕ) (A : Plan) : Agree j A (cap j A) := by
  unfold Agree cap
  rw [List.filter_filter]
  simp

theorem cap_hops (j : ℕ) (A : Plan) : Agree j (hops A) (hops (cap j A)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have he : cap j (a::A) = if Nat.ble a.deg j then a :: cap j A else cap j A :=
      List.filter_cons
    rw [he,hops]
    split
    · have h : Agree j (A.map (around a)) ((cap j A).map (around a)) :=
        (cap_agree j A).map (by
          intro b
          change b.deg ≤ a.deg + b.deg
          omega)
      exact (self j [along a]).append (h.append ih)
    next ha =>
      have h : Agree j (along a :: A.map (around a)) [] := by
        simp only [Nat.ble_eq] at ha
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp only [Nat.ble_eq]
        rcases List.mem_cons.mp hb with rfl|hb
        · change ¬ a.deg + a.deg ≤ j
          omega
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
        change ¬ a.deg + c.deg ≤ j
        omega
      exact h.append ih

theorem Agree.hop (h : Agree j A B) : Agree j (hops A) (hops B) := by
  have hx := cap_hops j A
  have hy := cap_hops j B
  unfold Agree at *
  rw [hx,hy,h]

theorem Agree.act (h : Agree j A B) (g : Agree j C D) :
    Agree j (couple scatter A C) (couple scatter B D) :=
  h.cross g (fun _ _ => rfl)

end Bilayer.Triplet.Cluster.Diagram.Preserve
