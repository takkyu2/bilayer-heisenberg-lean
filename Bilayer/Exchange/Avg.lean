module

public import Bilayer.Exchange.Better
public import Bilayer.Marker.Projected
public import Bilayer.Counted.Slope
public import Bilayer.Marker.Mono

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker.Exchange
open Function Translation Spin Corner Paths

open Diagram Diagram.Compact Diagram.Weighted Counted

/-! # A first-exit bound using only the averaged inequalities -/

def Averaged (z U p a b R V L M : ℝ) (f : ℕ → ℝ) : Prop :=
  U ≤ 1/4 ∧ 2*z^2+b+R ≤ 1 ∧ 2/9 ≤ q z ∧ 0 ≤ p ∧ p ≤ 1/32 ∧ 18*stake z p ≤ a ∧
  (∀ u ∈ Set.Icc (0:ℝ) U, singleMax z u a + R ≤ 1) ∧
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    average z u p a b R w f d ≤ 6*(V+M*(U-u)+4*credit (raised u) + L*(d-4*w/R))

variable {f : ℕ → ℝ}
variable {n D m : ℕ} {G p z t g a b R V K L U E M : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

theorem inside_avg (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (hb : 0 ≤ b) (hR : 0 < R)
    (h : Averaged z U p a b R V L M f)
    {u : ℝ → ℝ}
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Prepaid z (u s) p a b R f (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E) :
    sizeAt n z A t < R := by
  by_contra! hr
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.le (size_cont z n A t)
    (show R ∈ Set.Icc _ _ from ⟨by rw [size_start hw]; exact hR.le,hr⟩)
  have hp : 0 < s := hs.1.lt_of_ne fun h => hR.ne (by rw [← hs',← h,size_start hw])
  have hsg : g ≤ (48*s)⁻¹ := by
    have h₁ := one_div_le_one_div_of_le hp hs.2
    rw [one_div,one_div,he] at h₁
    rw [mul_inv]
    linarith
  have ht' := real_profile hz hp.le n A
  rw [hs'] at ht'
  obtain ⟨hu,hc,hd⟩ := hP s ⟨hp,hs.2⟩
  obtain ⟨hU,hz',hq,hp₀,hp',ha,hS,hf⟩ := h
  have hv (d : ℕ) (had : d ≤ 4) := hf _ hu _ ht'.range d had
  have hx : centre n z s A + Diagram.delta n z A s =
      cumulant (scaled z n ((48*s)⁻¹)⁻¹) := by rw [Diagram.delta,inv_inv]; abel
  let b' := total (hit (ex n) (hit 0 (Diagram.delta n z A s)))
  have hv' (d : ℕ) (had : d ≤ 4) :
      average z (u s) p a b R b' f d ≤
        6*(V + M*(U-u s) + 4*credit (raised (u s))-L*(4*b'/R)) + 6*L*d :=
    (hv d had).trans_eq (by dsimp [b']; ring)
  have hy := required ht' hn hz (by linarith [ht'.range.2]) hq hu.1 (hu.2.trans hU) hp₀ hp' ha hb (hg.trans_le hsg) (hS _ hu) hc hx hd hv'
  have hh : L*(4*b'/R)*R = L*(4*b') := by field_simp
  change 6*((48*s)⁻¹+4*credit (raised (u s)))*R ≤ 6*E +
    6*(V+M*(U-u s)+4*credit (raised (u s))-L*(4*b'/R))*R+6*L*(4*b') at hy
  linarith only [hh,hE s ⟨hp,hs.2⟩,hy]

end Bilayer.Triplet.Cluster.Marker.Exchange
