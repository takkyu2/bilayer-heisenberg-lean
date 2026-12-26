module

public import Bilayer.Reduction.Alias
public import XXZ.AtlasMotions

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasMotions. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

theorem oriented {x e} (hx : Dots.Atlas.motion x) (he : Dots.Atlas.transfer e) (hs : Dots.Atlas.pairTest x e) :
    ∀ᶠ w in large, moment w (Dots.unpack (Dots.Atlas.lhs x e)) = moment w (Dots.unpack (Dots.Atlas.rhs x e)) := by
  have hh := Bool.and_eq_true_iff.mp hx
  have hd := Dots.scanned hh.2
  simp only [Dots.Atlas.transfer,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at he
  simp only [Dots.Atlas.pairTest,Nat.beq_eq] at hs
  rw [← hs] at he
  let a := Dots.picture (Dots.Atlas.hi x) (Dots.Atlas.arity x)
  let b := Dots.picture (Dots.Atlas.lo x) (Dots.Atlas.arity x)
  have hp : ((Dots.carry a (Dots.Atlas.start e)).map Dots.order).Perm ((Dots.carry a (Dots.Atlas.finishPairs e)).map Dots.order) := by
    rw [Dots.Atlas.reordering,Dots.Atlas.reordering]
    exact he.2.map _
  have hn : (Dots.flat (Dots.carry a (Dots.Atlas.start e))).Nodup := by
    rw [Dots.flat_map]
    exact he.1.2.map (Dots.picture_inj hh.1)
  have ha : Dots.carry a (Dots.Atlas.finishPairs e) = Dots.carry (Dots.Atlas.turns x) (Dots.carry b (Dots.Atlas.finishPairs e)) := by
    have hm := (Bool.and_eq_true_iff.mp he.1.1.2).2
    have hu (i) (hi' : i ∈ Dots.flat (Dots.Atlas.finishPairs e)) : a i = Dots.Atlas.turns x (b i) := by
      have ht := of_decide_eq_true (List.all_eq_true.mp hm i hi')
      simpa [a,b,Dots.picture,ht] using eq_of_beq (hd i (Nat.zero_le _) (by omega))
    simp only [Dots.carry,List.map_map]
    apply List.map_congr_left
    rintro ⟨i,j⟩ h
    have hi' : i ∈ Dots.flat (Dots.Atlas.finishPairs e) := List.mem_flatMap.mpr ⟨(i,j),h,by simp⟩
    have hj' : j ∈ Dots.flat (Dots.Atlas.finishPairs e) := List.mem_flatMap.mpr ⟨(i,j),h,by simp⟩
    simp [Prod.map,hu _ hi',hu _ hj']
  filter_upwards [perm_moment hp hn] with w hw
  rw [ha] at hw
  rw [Dots.Atlas.lhs,Dots.Atlas.rhs,Dots.match_eq _ he.1.1.1,Dots.match_eq _ he.1.1.2]
  exact hw.trans ((moved w _).carry_ev _)

end XY.Square.Layers.Atlas
