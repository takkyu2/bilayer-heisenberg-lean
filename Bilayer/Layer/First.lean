module

public import Bilayer.Layer.Second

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

theorem input_sym (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u) (k : ℕ) :
    SquareSym (input u k) := by
  obtain ⟨I,hI,_⟩ := spectral_rule hn hg hu
  rw [← observe_mono hI]
  exact observe_sym _ _

theorem one_disc : disc 1 = {(0,0),(1,0),(-1,0),(0,1),(0,-1)} := by
  ext ⟨i,j⟩
  simp only [mem_disc,XY.Square.SwapTail.count,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem one_sum {f : Cell → ℝ} (h : SquareSym f) (q : Rung n) :
    ∑ z ∈ disc 1, dihedral q z * f z = f (0,0) + 4*gamma q*f (1,0) := by
  rw [one_disc]
  have h₁ : f (-1,0) = f (1,0) := h.flip' 1 0
  have h₂ : f (0,1) = f (1,0) := h.swap 1 0
  have h₃ : f (0,-1) = f (0,1) := h.flip 0 1
  norm_num [dihedral,gamma,h₁,h₂,h₃,cosC_neg]
  ring

theorem one_mean (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hI : ∀ p k, I p (Pole.mono k) = spectrum u p k) (q : Rung n) :
    average I q (Pole.mono 1) = (4+4*gamma q)*planeC u + g*rungC u := by
  have hm (p : Mode n) : zeta (mirrorX p) = zeta p := by
    simp [mirrorX,zeta,parityM,gamma]
  simp only [average_apply,reflected_apply,hI,spectrum_one hn hg hu,hm]
  simp [parityM,zeta,mirrorX,branch,sublatticeSign,Resolution.gamma_corner]
  ring

theorem first_coeff (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    input u 1 (0,0) = 4*planeC u + g*rungC u ∧ input u 1 (1,0) = planeC u := by
  obtain ⟨I,hI,_⟩ := spectral_rule hn hg hu
  have h (q : Rung n) := average_odd hu (by decide : Odd 1) (by unfold side; omega) hI q
  simp only [one_mean hn hg hu hI,one_sum (input_sym hn hg hu 1)] at h
  have h₀ := h 0
  have h₁ := h (0+Resolution.corner n)
  rw [Resolution.gamma_corner,gamma_zero] at h₁
  rw [gamma_zero] at h₀
  constructor <;> linarith

def first (z : Cell) : Lin :=
  if z = (0,0) then Lin.c 27 (-4) ++ Lin.shift (Lin.c 3 (-1)) else Lin.c 27 (-1)

theorem first_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {z : Cell} (hz : z ∈ disc 1) : Lin.val u (first z) = 12 * input u 1 z := by
  have hn' : 0 < n := by unfold side at hn; omega
  obtain ⟨h₀,h₁⟩ := first_coeff hn' hg hu
  have hs := input_sym hn' hg hu 1
  rw [one_disc] at hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [first,Signal.obs_plane hn hg hu,Signal.obs_rung hn hg hu,h₀,h₁,hs.flip' 1 0,
      hs.flip 0 1,hs.swap 1 0]; ring

end Bilayer.Layer
