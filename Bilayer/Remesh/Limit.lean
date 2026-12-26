module

public import Bilayer.Remesh.Balance

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

def level (N n : ℕ) := n / N - 1
def coarse (N n : ℕ) := N * (level N n + 1)

variable {N : ℕ}

theorem cofinal (hN : 0 < N) : Tendsto (level N) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop ((i+1)*N)] with n hn
  have h := (Nat.le_div_iff_mul_le hN).mpr hn
  unfold level
  omega

theorem floor_bounds (hN : 0 < N) (hn : N ≤ n) :
    0 < coarse N n ∧ coarse N n ≤ n ∧ n ≤ coarse N n + N := by
  have hh : 1 ≤ n/N := (Nat.le_div_iff_mul_le hN).mpr (by simpa using hn)
  rw [coarse,level,Nat.sub_add_cancel hh]
  have he := Nat.mod_add_div n N
  have hm := Nat.mod_lt n hN
  exact ⟨Nat.mul_pos hN hh,by omega,by omega⟩

theorem fraction_limit (hN : 0 < N) :
    Tendsto (fun n : ℕ => (coarse N n:ℝ)/n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (N:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1-(N:ℝ)/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hN.trans_le hn
    have h' : (n:ℝ) ≤ coarse N n + (N:ℝ) := by exact_mod_cast (floor_bounds hN hn).2.2
    change 1 - _ ≤ _
    rw [show 1-(N:ℝ)/n=((n:ℝ)-N)/n from by field_simp]
    exact (div_le_div_of_nonneg_right (by linarith) hpos.le)
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hN.trans_le hn
    exact (div_le_one hpos).mpr (by exact_mod_cast (floor_bounds hN hn).2.1)

theorem ratio_allowance (hN : 0 < N) {K t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, (1-(coarse N n:ℝ)/n)*K ≤ t := by
  have h : Tendsto (fun n : ℕ => (1-(coarse N n:ℝ)/n)*K) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (fraction_limit hN)).mul_const K
  exact h.eventually (ge_mem_nhds ht)

theorem lost_area (hn : 0 < n) (hd : 0 < d) (hu : 1-d/8 ≤ (m:ℝ)/n) :
    (n:ℝ)^2 - m^2 ≤ d*n^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh := (le_div_iff₀ hp).mp hu
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,sq_nonneg ((n:ℝ)-m),
    mul_nonneg hd.le (sq_nonneg (n:ℝ))]

end Bilayer.Remesh
