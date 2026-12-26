module

public import Bilayer.Blend.Anchor
public import Bilayer.Adjacent.Centre

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Paths Adjacent

variable {p A B : ℝ} {e : Record}

theorem preserve (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) (h : Ready c (e :: L))
    (ha : cash (sumPlan s (xs [e])) + total (interpret n z t (xs L)) ≤ A)
    (hb : total (interpret n z t (ws (e :: L))) ≤ B)
    (ho : actualPaths n e) (hp : 1152*s.limit^2 = p)
    (he : 12*stake z p ≤ cash (sumPlan s (xs [e]))) :
    Compatible z (rate v t) p A B
      (centre n z t (Compact.expand (raw (complete c v (e :: L))))) := by
  have h₁ : Ready c [e] := fun a ha => h _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp ha)))
  have h₂ : Ready c L := fun a ha => h a (List.mem_cons_of_mem e ha)
  have ht := profile h₂ hs hc hr v le_rfl le_rfl
  have hm : 1152*t^2 ≤ p := by
    rw [← hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.nonneg hr.le 2) (by norm_num)
  refine ⟨⟨profile h hs hc hr v (tail hr ha) hb,?_⟩,?_⟩
  · intro i j hj
    have hx := (ht.2 j i (link_symm hj)).1
    rw [raw_complete,expand_input,extra n hr.pos] at hx
    rw [raw_complete,expand_input,extra n hr.pos,split_extra,map_add,origin hn hs hc h₁ ho hr.pos,
      map_add,add_right_comm]
    have he' := remainder_le hn hr.pos (by positivity : 0 ≤ 1152*t^2) hm hj
    refine (total_add _ _).trans ?_
    linarith only [ha,he,hx,he']
  intro j i hj l hl
  have hx := (ht.2 j l hl).1
  rw [raw_complete,expand_input,extra n hr.pos] at hx
  rw [raw_complete,expand_input,extra n hr.pos,split_extra,map_add (hit j),origin hn hs hc h₁ ho hr.pos,
    add_right_comm,map_add]
  have he' := Overlap.other_remainder hn hr.pos (by positivity : 0 ≤ 1152*t^2) hm (link_symm hj) l
  refine (total_add _ _).trans ?_
  linarith only [ha,he,hx,he']

theorem compatible (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    (hr : Domain s z t) (ht : 0 < s.limit) (v : List (ℕ × ℕ)) (h : Ready c (e :: L))
    {a b : ℕ} (ha : Priced s m (xs L) a) (hb : Priced s m (ws (e :: L)) b)
    (ha' : cash (sumPlan s (xs [e])) + cash a ≤ A) (hb' : cash b ≤ B)
    (ho : actualPaths n e) (hp : 1152*s.limit^2 = p)
    (he : 12*stake z p ≤ cash (sumPlan s (xs [e]))) :
    Compatible z (rate v t) p A B
      (centre n z t (Compact.expand (raw (complete c v (e :: L))))) :=
  preserve hs hc hn hr v h ((add_le_add le_rfl (priced_bound hr ht ha)).trans ha')
    ((priced_bound hr ht hb).trans hb') ho hp he

end Bilayer.Triplet.Cluster.Diagram.Blend
