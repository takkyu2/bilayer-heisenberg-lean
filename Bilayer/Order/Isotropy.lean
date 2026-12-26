module

public import Bilayer.Order.Variational

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # The three axes in an exact canonical ground state -/

theorem turn_ground {u : Wave P} (hu : Ground P u) : Ground P (turn u) := by
  have h := E_turn u u
  simp only [E,prodR,L,Ward.excitation_residue,residue_self,turn_mass,hu.1] at h
  exact ⟨(turn_mass _).trans hu.1,fun v hv => by linarith [hu.2 v hv]⟩

theorem turn_R (i : Site P) (v : Wave P) :
    turn (R i v) = -Complex.I • X i (turn v) := by
  let a : Site P → ℝ := fun j => if j = i then -1 else 0
  have hb : B a v = R i v := by
    funext σ; rw [B,sum_eq_single i]
    · simp [a]
    · intro j _ hj; simp [a,hj]
    · simp
  have ha : diagonalSpin (mode a) (turn v) = -X i (turn v) := by
    funext σ; simp [diagonalSpin,mode,a,ite_mul]
  rw [← hb,turn_B,ha,smul_neg,neg_smul]

theorem avg_scale {z : ℂ} (hz : ‖z‖ = 1) (v : Wave P) (O : Op P) :
    avg (z • v) O = avg v O := by
  rw [avg,map_smul,scale_both,hz,one_pow,one_mul,avg]

theorem RR_eq (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (i j : Site (box n g)) : avg u (R i * R j) = -avg u (X i * X j) := by
  obtain ⟨z,hz,ht⟩ := box_unique hg hu (turn_ground hu)
  have he : prodR (turn (R i u)) (turn (R j u)) = prodR (R i u) (R j u) := by
    simp only [prodR,turn_pair]
  rw [turn_R,turn_R,scale_both,norm_neg,Complex.norm_I,one_pow,one_mul,
    X_adj,← mul_apply_eq_comp,R_adj,← mul_apply_eq_comp] at he
  change avg (turn u) (X i * X j) = -avg u (R i * R j) at he
  rw [ht,avg_scale hz] at he
  linarith

theorem RR_TT {u : Wave P} (hu : Sector 0 u) {i j : Site P} (hij : i ≠ j) :
    avg u (R i * R j) = -avg u (T i * T j) := by
  simp only [avg,prodR,pairing,Complex.re_sum,← sum_neg_distrib,mul_apply_eq_comp,
    T_apply,R_apply,toggle_other _ hij.symm]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hσ : charge σ = 0
  · by_cases he : σ i = σ j
    · have hd : charge (toggle j (toggle i σ)) ≠ 0 := by
        rw [charge_toggle,charge_toggle,hσ,toggle_other _ hij.symm,he]
        cases σ j <;> norm_num [delta]
      simp [hu _ hd]
    revert he; cases σ i <;> cases σ j <;> simp [spin]
  simp [hu _ hσ]

/-- Physical spin correlations. The diagonal of C is 1/4. -/
def C (u : Wave P) (i j : Site P) := avg u (X i * X j) / 4

theorem C_diag {u : Wave P} (hu : mass u = 1) (i : Site P) : C u i i = 1/4 := by
  rw [C,XX,avg,one_apply_eq_self,prodR_self,hu]

theorem C_symm (u : Wave P) (i j : Site P) : C u i j = C u j i := by
  rw [C,(X_X i j).eq,C]

theorem C_eq (u : Wave P) (i j : Site P) :
    C u i j = (∑ σ, ‖u σ‖^2 * (spin (σ i) * spin (σ j))) / 4 := by
  rw [C,avg,mul_apply_eq_comp,← X_adj]
  simp only [prodR,pairing,Complex.re_sum,X_apply,dot_diagonal]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [dotRe,self_dot,mul_comm]

theorem isotropy (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    {i j : Site (box n g)} (hij : i ≠ j) :
    avg u (T i * T j) = 4 * C u i j ∧ swapCost u i j = 1/2 + 6 * C u i j := by
  have hs := swap_avg u hij
  have h₁ := RR_eq hg hu i j
  have h₂ := RR_TT (box_singlet hg hu).1 hij
  rw [hu.1] at hs
  unfold C
  constructor <;> linarith

theorem corr_sign (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (e : Link (box n g)) : C u (src e) (dst e) ≤ 0 := by
  have hm : Ground (box n g) (marshall u) :=
    ⟨(marshall_mass _).trans hu.1,fun φ hφ => (marshall_energy _).trans (hu.2 φ hφ)⟩
  obtain ⟨z,hz,he⟩ := box_unique hg hu hm
  have hh : avg (marshall u) (T (src e) * T (dst e)) ≤ 0 := by
    simp only [avg,prodR,pairing,Complex.re_sum,mul_apply_eq_comp,T_apply]
    apply sum_nonpos
    intro σ _
    simp only [marshall,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,src,dst,
      parity_toggle_B,parity_toggle_A]
    rw [mul_mul_mul_comm,mul_neg,← sq,parity_sq]
    simp only [neg_mul,one_mul,neg_nonpos]
    positivity
  rw [he,avg_scale hz,(isotropy hg hu (across e e)).1] at hh
  linarith

end Bilayer.Order
