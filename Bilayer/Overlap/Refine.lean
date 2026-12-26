module

public import Bilayer.Overlap.Anchor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Paths

/-! # Preserve the reservation for the explicit two-step paths -/

variable {p A B : ℝ} {e : Record}

theorem improved (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) (h : Ready c (e :: L))
    (ha : cash (budget s m (xs (e :: L))) ≤ A) (hb : cash (budget s m (ws (e :: L))) ≤ B)
    (ha' : cash (sumPlan s (xs [e])) + cash (budget s m (xs L)) ≤ A)
    (ho : actualPaths n e) (hp : 1152*s.limit^2 = p)
    (he : 12*stake z p ≤ cash (sumPlan s (xs [e]))) :
    Refined z (rate v t) p A B
      (centre n z t (Compact.expand (raw (complete c v (e :: L))))) := by
  refine ⟨profile h hs hc hr v ha hb,?_⟩
  intro i j hj
  have h₁ : Ready c [e] := fun a ha => h _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp ha)))
  have h₂ : Ready c L := fun a ha => h a (List.mem_cons_of_mem e ha)
  have hy := profile (m:=m) h₂ hs hc hr v le_rfl le_rfl
  have hx := (hy.2 j i (link_symm hj)).1
  rw [raw_complete,expand_input,extra n hr.pos] at hx
  rw [raw_complete,expand_input,extra n hr.pos,split_extra,map_add,origin hn hs hc h₁ ho hr.pos,
    map_add,add_right_comm]
  have hm : 1152*t^2 ≤ p := by
    rw [← hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.nonneg hr.le 2) (by norm_num)
  have he' := remainder_le hn hr.pos (by positivity : 0 ≤ 1152*t^2) hm hj
  refine (total_add _ _).trans ?_
  linarith only [ha',he,hx,he']


end Bilayer.Triplet.Cluster.Diagram.Overlap
