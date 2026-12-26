module

public import Bilayer.Pole.Outside
public import Bilayer.Dynamic.Frame

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {x y : Addr} {i j : Vertex n}
set_option maxHeartbeats 500000

/-- A plane displacement and either relative sublattice. A rung takes a
step without a planar displacement. -/
def reachSet (k : ℕ) : Finset Addr :=
  let d := Finset.Icc (-(k:ℤ)) (k:ℤ)
  ((d ×ˢ d) ×ˢ (univ : Finset Bool)).filter fun x => |x.1.1| + |x.1.2| ≤ (k : ℤ)

theorem in_reach : x ∈ reachSet k ↔ |x.1.1| + |x.1.2| ≤ (k : ℤ) := by
  simp only [reachSet,mem_filter,mem_product,mem_Icc,mem_univ,and_true]
  have h₁ := abs_nonneg x.1.1
  have h₂ := abs_nonneg x.1.2
  have h₃ := (abs_le.mp (le_refl |x.1.1|))
  have h₄ := (abs_le.mp (le_refl |x.1.2|))
  omega

theorem within (hx : x ∈ reachSet k) : Pauli.Patch.Inside k x.1 := by
  rw [in_reach] at hx
  unfold Pauli.Patch.Inside
  have h₁ := abs_nonneg x.1.1
  have h₂ := abs_nonneg x.1.2
  omega

theorem root_inj (hn : 2*k < side n) (i : Vertex n) :
    Set.InjOn (place i) (reachSet k : Set Addr) := by
  intro a ha b hb h
  simp only [place,Prod.mk.injEq,add_right_inj,Bool.xor_right_inj] at h
  exact Prod.ext (Pauli.Patch.q_inj (box_large 0 hn) (within ha) (within hb) h.1) h.2

theorem link_range (e : Bond n) :
    ∃ y ∈ reachSet 1, place (firstSite e) y = lastSite e ∧
      place (lastSite e) (rev y) = firstSite e := by
  let δ : Fin 5 → Cell := ![(0,0),(1,0),(0,1),(-1,0),(0,-1)]
  have he : wrap n (δ e.2) = displacement n e.2 := by
    generalize e.2 = b
    fin_cases b <;> simp [wrap,δ,displacement]
  refine ⟨(-(δ e.2),true),?_,?_,?_⟩
  · rw [in_reach]
    generalize e.2 = b
    fin_cases b <;> norm_num [δ]
  · simp [place,firstSite,lastSite,he,sub_eq_add_neg]
  simp [place,firstSite,lastSite,rev,he]

theorem joined_step (hx : x ∈ reachSet k) (hy : y ∈ reachSet 1) :
    join x y ∈ reachSet (k+1) := by
  simp only [in_reach,join,Prod.fst_add,Prod.snd_add] at *
  have h₁ := abs_add_le x.1.1 y.1.1
  have h₂ := abs_add_le x.1.2 y.1.2
  omega

theorem pulse_support (h : reach (pulse j) k i) :
    ∃ x ∈ reachSet k, place j x = i := by
  induction k generalizing i with
  | zero =>
    have hij : i = j := by simpa [reach,pulse] using h
    exact ⟨home,by simp [in_reach,home],(place_home j).trans hij.symm⟩
  | succ k ih =>
    have prev (a : Vertex n) (ha : reach (pulse j) k a) :
        ∃ x ∈ reachSet (k+1), place j x = a := by
      obtain ⟨x,hx,h⟩ := ih ha
      refine ⟨x,?_,h⟩
      rw [in_reach] at hx ⊢
      omega
    rcases h with h | ⟨e,he,hi⟩
    · exact prev _ h
    obtain ⟨y,hy,he₁,he₂⟩ := link_range e
    rcases he with he | he <;> rcases hi with rfl | rfl
    · exact prev _ he
    · obtain ⟨x,hx,h⟩ := ih he
      exact ⟨_,joined_step hx hy,by rw [place_join,h,he₁]⟩
    · obtain ⟨x,hx,h⟩ := ih he
      have hy' : rev y ∈ reachSet 1 := by simpa [in_reach,rev] using hy
      exact ⟨_,joined_step hx hy',by rw [place_join,h,he₂]⟩
    exact prev _ he

theorem sum_odd (hu : Ground (box n g) u) (hk : Odd k) (hn : 2*k < side n)
    (j : Vertex n) (w : Vertex n → ℝ) :
    ∑ i : Vertex n, data u i j k * w i =
      ∑ x ∈ reachSet k, data u (place j x) j k * w (place j x) := by
  symm
  refine (sum_image (f:=fun i : Vertex n => data u i j k * w i) (root_inj hn j)).symm.trans ?_
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  rw [outside hu hk (fun h => hi (mem_image.mpr (pulse_support h))),zero_mul]

end Bilayer.Pole
