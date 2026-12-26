module

public import Bilayer.Cluster.Bridge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Function Translation


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # A gap estimate charging a single constant for every nonempty support -/

variable {x : Poly R} {V : Op R} {ε t K D : ℝ} {e : ℂ}

theorem projected (hx : x 0 = 1) (he : Equation V t x e)
    (ht : 0 ≤ t) (hε : 0 < ε)
    (hb : ∀ z : Poly R, z 0 = 0 →
      t * total (stripVac (fluct V x z)) + D * total z ≤ total (number z))
    {w : Poly R} (hw : w ≠ 0) (hw' : Equation V t w (e + (ε:ℂ))) :
    D ≤ ε := by
  let y := reciprocal x * w
  have hxy : x * y = w := by rw [show y = reciprocal x * w from rfl, ← mul_assoc,
    mul_reciprocal hx,one_mul]
  have hy := transformed_excitation hx he y (ε := ε) (by rw [hxy]; exact hw')
  let z := stripVac y
  have hz : z 0 = 0 := by simp [z]
  have hnz : z ≠ 0 := by
    intro hn
    have hn' : y = y 0 • (1 : Poly R) := sub_eq_zero.mp hn
    have h₁ : w = y 0 • x := by rw [← hxy, hn', mul_smul_comm, mul_one]; simp
    have h₂ : Equation V t w e := by
      rw [h₁]
      unfold Equation at *
      rw [map_smul, map_smul, smul_comm (t:ℂ), ← smul_add, he, smul_comm]
    have heq : (ε:ℂ) • w = 0 := by
      have e' := Eq.trans (show number w + (t:ℂ) • V w = _ from hw').symm h₂
      rw [add_smul, add_eq_left] at e'
      exact e'
    exact hw ((smul_eq_zero.mp heq).resolve_left (by exact_mod_cast hε.ne'))
  have hz' : 0 < total z :=
    (total_nonneg z).lt_of_ne (fun h => hnz (total_eq_zero.mp h.symm))
  have heq : number z = (ε:ℂ) • z - (t:ℂ) • stripVac (fluct V x z) :=
    eq_sub_of_add_eq hy
  have h₁ := total_sub ((ε:ℂ) • z) ((t:ℂ) • stripVac (fluct V x z))
  rw [← heq,total_smul,total_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hε,abs_of_nonneg ht] at h₁
  exact (mul_le_mul_iff_left₀ hz').mp (by linarith only [h₁,hb z hz])

variable {n : ℕ} {z u g G : ℝ}

theorem gap_of_projected (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hg : 0 < g) (hG : G ≤ g)
    (hb : ∀ Y : BellVec n, Y 0 = 0 →
      total (stripVac (column z u (cumulant (scaled z n g⁻¹)) Y)) + (G-K)*total Y ≤
      (G + 4*credit u) * total (number Y))
    {X : Wave (box n g)} (hx : Ground (box n g) X) :
    RayleighGap (box n g) X (g-K) := by
  let v' := (g+4*credit u)⁻¹
  have hf : 0 ≤ credit u := by unfold credit; positivity
  have hv : 0 < v' := by unfold v'; positivity
  have ht : (1 - v' * (4*credit u))*g⁻¹ = v' := by
    unfold v'
    field_simp
    ring
  have hprod : v' * (g+4*credit u) = 1 := inv_mul_cancel₀ (by positivity)
  have hprice (Y : BellVec n) (hy : Y 0 = 0) :
      v' * total (stripVac (fluct (reduced z u n) (scaled z n g⁻¹) Y)) +
        (v' * (g-K)) * total Y ≤ total (number Y) := by
    rw [← at_ground hn hz u (scaled_vac z n (inv_pos.mpr hg).le)]
    have h := mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr (total_le_number hy))
    linarith only [mul_le_mul_of_nonneg_left (hb Y hy) hv.le,
      mul_nonneg hv.le h,congrArg (fun r : ℝ => r * total (number Y)) hprod]
  apply gap_of_eigen hg.le hx
  intro ε v hp hne hev
  have h₁ := encode_eigen hg (n := n) X v hev
  have hn' : encode (R := Rung n) v ≠ 0 :=
    fun h' => hne (encode_injective (R := Rung n) (h'.trans (map_zero (encode (R := Rung n))).symm))
  have hm : tilt z (encode (R := Rung n) v) ≠ 0 :=
    fun h' => hn' (tilt_injective hz (h'.trans (map_zero _).symm))
  have h₂ := (h₁.tilted hz).corrected ht
  rw [mul_add,← Complex.ofReal_mul,← mul_assoc _ g⁻¹ ε,ht] at h₂
  have h₃ := ((branch_equation hg (n:=n) hx).tilted hz).corrected ht
  have hh := projected (scaled_vac z n (inv_pos.mpr hg).le) h₃ hv.le
    (mul_pos hv hp) hprice hm h₂
  exact (mul_le_mul_iff_right₀ hv).mp hh

end Bilayer.Triplet.Cluster.Counted
