module

public import Bilayer.Range.Frame

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

open Pauli.Patch (Inside q_inj)

variable {a : Atlas} {c : Chart P} {r : Cells P} {b : Bool} {l t L : List Pin}
  {M : List Cell} {z : ℕ → ℕ} {y m : ℕ}

theorem far {j : Site P} (h : Laid a c r) (g : Footprint a b L M)
    (hj : j ∉ points r b L M c) (hb : j.2 ≠ b) {i : Pin} (hi : i ∈ L) :
    liftCode (j.1 - (c i).1) = 8 := by
  rw [liftCode]
  split
  · rename_i he
    exfalso
    obtain ⟨w,hw,hq⟩ := he
    apply hj
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨(a i).1+w,g.2.2.2.2.1 i hi w hw,?_⟩
    apply Prod.ext
    · change r + q P ((a i).1+w) = j.1
      rw [map_add,← add_assoc,← show (c i).1 = r+q P (a i).1 by rw [h.loc i]; rfl,
        hq,add_sub_cancel]
    exact (Bool.eq_not_of_ne hb).symm
  rfl

theorem exterior_one {j : Site P} (h : Laid a c r) (g : Footprint a b L M)
    (hz : z 8 = 0) (hl : l ⊆ L) (hj : j ∉ points r b L M c) :
    half c (long z P) b l t y m j = 1 := by
  rw [half,ite_eq_right (points_off hl hj)]
  split
  · rename_i he
    have ht (p : Bool) : tick c y j p = 1 := by
      simp [tick,assign,dite_eq_right (facing h g hj he.1)]
    have hf (u : Bool) : field c (long z P) (marked c l) m j u = 1 := by
      refine prod_eq_one fun s hs => ?_
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hs
      have hx := far h g hj he.1 (hl (List.mem_toFinset.mp hi))
      simp [long,hx,off z hz]
    rw [freeField,hf,hf,ht,ht]
    norm_num
  rfl

theorem half_restrict (h : Laid a c r) (hw : Large P 16) (g : Footprint a b L M)
    (hz : z 8 = 0) (hl : l ⊆ L) :
    (∏ j, half c (long z P) b l t y m j) =
      (L.map (fun i => half c (long z P) b l t y m (c i))).prod *
      (M.map (fun v => half c (long z P) b l t y m (place r (!b) v))).prod := by
  rw [← prod_subset (subset_univ (points r b L M c).toFinset)
    (fun j _ hj => exterior_one h g hz hl (by simpa using hj)),
    List.prod_toFinset _ (points_nodup h hw g)]
  simp only [points,List.map_append,List.prod_append,List.map_map,Function.comp_def]

end Bilayer.Range
