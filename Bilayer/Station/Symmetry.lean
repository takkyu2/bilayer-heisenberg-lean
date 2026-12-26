module

public import Bilayer.Dynamic.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open scoped BigOperators
variable {P : Period} {n : ℕ} {g : ℝ}
variable {u : Wave (box n g)} {i j k l : Addr}

/-! # Stationarity of two ordered current probes

The two legs need not be bonds or disjoint. The identities are for the
unmodified finite Hamiltonian, before any weak limit. -/

open Lin

def pairRow (i j k l : Addr) :=
  Lin.diff (zfan l (zout i j k l)) (zfan k (zin i j k l))

def equality (i j k l : Addr) :=
  compact (Lin.diff (pairRow i j k l) (pairRow k l i j))

theorem value_pair (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hi : Close 5 i) (hj : Close 5 j) (hk : Close 5 k) (hl : Close 5 l)
    (he : i ≠ j) (hf : k ≠ l) :
    val u (pairRow i j k l) =
      𝔼 p : Pose n, 3 * prodR (Dynamic.current (view p i) (view p j) u)
        (Dynamic.deriv (Dynamic.current (view p k) (view p l)) u) := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have hi' := hi.near (by decide)
  have hj' := hj.near (by decide)
  have hk' := hk.near (by decide)
  have hl' := hl.near (by decide)
  have he' (p : Pose n) : view p i ≠ view p j := mt (inj_site g hn hi' hj' p).mp he
  have hf' (p : Pose n) : view p k ≠ view p l := mt (inj_site g hn hk' hl' p).mp hf
  simp only [pairRow,val_diff,val_zfan,val_zout hn hu.1,val_zin hn hu.1,
    flow_deriv hz hv (he' _) (hf' _),from_view hn hg,expect_sub_distrib,expect_fan]
  symm
  refine congrArg₂ (· - ·) ?_ ?_
  · exact fan_congr hl fun _ hm => mean_out hn u hi' hj' hk' hl' (hm.near (by decide))
  exact fan_congr hk fun _ hm => mean_in hn u hi' hj' hk' hl' (hm.near (by decide))

theorem no_cost (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hi : Close 5 i) (hj : Close 5 j) (hk : Close 5 k) (hl : Close 5 l)
    (he : i ≠ j) (hf : k ≠ l) :
    val u (equality i j k l) = 0 := by
  rw [equality,val_compact,val_diff,sub_eq_zero,
    value_pair hn hg hu hi hj hk hl he hf,value_pair hn hg hu hk hl hi hj hf he]
  refine expect_congr rfl fun p _ => ?_
  rw [← double_L hu,← double_L hu,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    prodR_scale,prodR_scale,L_symm,prodR_comm]

end Bilayer.Station
