module

public import Bilayer.Overlap.Refine
public import Bilayer.Adjacent.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

open Paths Adjacent

variable {u v : ℝ} {i l : Rung n}

theorem other_remainder (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hv : u ≤ v) (hj : l ∈ links i) (k : Rung n) :
    total (away k (-Paths.packet z u l (Paths.walks l) + Paths.part z v i l)) ≤ 7 * stake z v := by
  have he : -Paths.packet z u l (Paths.walks l) + Paths.part z v i l =
      Paths.packet z (v-u) l (Paths.picked i l) - Paths.packet z u l (Paths.walks l \ Paths.picked i l) := by
    rw [← picked_eq,← Paths.packet_sub,Paths.packet,Paths.packet,Paths.packet,Paths.packet,sum_sdiff_eq_sub (chosen hj)]
    abel
  have hl : (Paths.walks l \ Paths.picked i l).card = 7 := by
    rw [card_sdiff_of_subset (chosen hj),walks_card hn,picked_card hn hj]
  refine (total_away k _).trans ?_
  rw [he]
  refine (total_sub _ _).trans ((add_le_add
    (Paths.packet_le hz (sub_nonneg.mpr hv) (chosen hj))
    (Paths.packet_le hz hu sdiff_subset)).trans ?_)
  rw [picked_card hn hj,hl]
  push_cast
  have ht := stake_nonneg hz (sub_nonneg.mpr hv)
  unfold stake at *
  linarith only [ht]



/-! # Preserve the reservation for the explicit two-step paths -/

variable {p A B : ℝ} {e : Record}

theorem compatible (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) (h : Ready c (e :: L))
    (ha : cash (budget s m (xs (e :: L))) ≤ A) (hb : cash (budget s m (ws (e :: L))) ≤ B)
    (ha' : cash (sumPlan s (xs [e])) + cash (budget s m (xs L)) ≤ A)
    (ho : actualPaths n e) (hp : 1152*s.limit^2 = p)
    (he : 12*stake z p ≤ cash (sumPlan s (xs [e]))) :
    Compatible z (rate v t) p A B
      (centre n z t (Compact.expand (raw (complete c v (e :: L))))) := by
  refine ⟨improved hs hc hn hr v h ha hb ha' ho hp he,?_⟩
  intro j i hj l hl
  have h₁ : Ready c [e] := fun a ha => h _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp ha)))
  have h₂ : Ready c L := fun a ha => h a (List.mem_cons_of_mem e ha)
  have hy := profile (m:=m) h₂ hs hc hr v le_rfl le_rfl
  have hx := (hy.2 j l hl).1
  rw [raw_complete,expand_input,extra n hr.pos] at hx
  rw [raw_complete,expand_input,extra n hr.pos,split_extra,map_add (hit j),origin hn hs hc h₁ ho hr.pos,
    add_right_comm,map_add]
  have hm : 1152*t^2 ≤ p := by
    rw [← hp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.nonneg hr.le 2) (by norm_num)
  have he' := other_remainder hn hr.pos (by positivity : 0 ≤ 1152*t^2) hm (link_symm hj) l
  refine (total_add _ _).trans ?_
  linarith only [ha',he,hx,he']


end Bilayer.Triplet.Cluster.Diagram.Overlap
