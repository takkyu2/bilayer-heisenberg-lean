module

public import Bilayer.Layer.Limit
public import Bilayer.Six.Energy

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

def pairRow (i k : Addr) :=
  Lin.zfan i (fun j => Lin.zfan k (fun l => Lin.zpair i j k l))

theorem pair_row_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {i k : Addr} (hi : Close 4 i) (hk : Close 4 k) :
    Lin.val u (pairRow i k) = 48 * 𝔼 p, data u (view p i) (view p k) 2 := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  have he (p : Pose n) : 48 * data u (view p i) (view p k) 2 =
      fan g i (fun j => fan g k (fun l =>
        pairForm (oneD u) (twoD u) (view p i) (view p j) (view p k) (view p l))) := by
    refine (measure_two hu hz hv (view p i) (view p k)).trans ?_
    simp only [from_view hn hg]
  simp only [mul_expect,he,expect_fan,pairRow,Lin.val_zfan,Lin.val_zpair hn hu.1]
  symm
  exact fan_congr hi fun j hj => fan_congr hk fun l hl =>
    mean_pair hn u (hi.near (by decide)) (hj.near (by decide))
      (hk.near (by decide)) (hl.near (by decide))

theorem data_shift (u : Wave (box n g)) (a t : Addr) (k : ℕ) :
    (𝔼 p, data u (view p (join t a)) (view p t) k) = around u k a := by
  refine Fintype.expect_equiv (reroot t) _ _ fun p => ?_
  rw [view_join]
  rfl

def second (a : Addr) :=
  pairRow (join (Six.tilt a) a) (Six.tilt a)

theorem second_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {a : Addr} (ha : Close 8 a) : Lin.val u (second a) = 48 * around u 2 a := by
  have h : Close 4 (Six.tilt a) ∧ Close 4 (join (Six.tilt a) a) := by
    simp [Dynamic.Close,Pauli.Patch.Inside,Six.tilt,Dynamic.join,abs_le] at ha ⊢
    omega
  rw [second,pair_row_val hn hg hu h.2 h.1,data_shift]

end Bilayer.Layer
