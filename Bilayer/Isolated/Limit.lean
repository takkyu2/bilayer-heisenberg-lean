module

public import Bilayer.Isolated.Tensor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

/-! # Relate an arbitrary bilayer limit to a half-filled single-layer limit -/

variable {ω : State} {η : XY.State}

def Matches (ω : State) (η : XY.State) : Prop :=
  ∀ x y : Cell, XY.Square.checkerCorr η x y = 2 * corr ω x y ∧
    (XY.corr η x y).re = 4 * corr ω x y

theorem continuous_checker (x y : Cell) :
    Continuous (fun η : XY.State => XY.Square.checkerCorr η x y) := by
  unfold XY.Square.checkerCorr XY.Square.joint XY.corr
  fun_prop

theorem continuous_hop (x y : Cell) :
    Continuous (fun η : XY.State => (XY.corr η x y).re) := by
  unfold XY.corr
  fun_prop

theorem realizes (hω : Bulk 0 ω) :
    ∃ η, XY.Square.Bulk (1/2) 1 2 η ∧ Matches ω η := by
  obtain ⟨N,w,hw,hN,H⟩ := hω
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hN.eventually (eventually_ge_atTop 1))
  let A := fun i : ℕ => i + k
  have ha : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  let n := N ∘ A
  let L := fun i => side (n i) - 3
  have hs (i) : side (n i) = L i + 3 := by
    have : 1 ≤ n i := hk _ (Nat.le_add_left k i)
    unfold L side
    omega
  have hl : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono ?_ (hN.comp ha)
    intro i
    change n i ≤ L i
    have := hs i
    unfold side at this
    omega
  choose u hu using fun i => exists_ground (plane (n i))
  obtain ⟨η,he,p,hp,hlp⟩ :=
    XY.Square.bulk_subseq L (fun i => liftWave (hs i) (u i)) hl
      (fun i => ground (hs i) (hu i))
  refine ⟨η,he,fun x y => ?_⟩
  have hc := ((continuous_corr x y).tendsto _).comp
    (H.comp (ha.comp hp.tendsto_atTop))
  have hb (i : ℕ) := compare (hs (p i)) (hu (p i)) (hw (A (p i))).ground x y
  constructor
  · refine tendsto_nhds_unique (((continuous_checker x y).tendsto _).comp hlp)
      ((hc.const_mul 2).congr' (Eventually.of_forall fun i => ?_))
    exact (hb i).1.symm
  refine tendsto_nhds_unique (((continuous_hop x y).tendsto _).comp hlp)
    ((hc.const_mul 4).congr' (Eventually.of_forall fun i => ?_))
  exact (hb i).2.symm

end Bilayer.Isolated
