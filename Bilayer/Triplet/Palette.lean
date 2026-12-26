module

public import Bilayer.Triplet.Chroma
public import Bilayer.Triplet.Joint

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Covariance of the physical Hamiltonian and the vacuum-normalized state -/

variable {i j : R}

omit [Fintype R] in
theorem chroma_write (k : Key R) (i j : R) (a b : Color) :
    chroma (writePair k i j a b) = writePair (chroma k) i j (cycle3 a) (cycle3 b) := by
  funext l
  simp only [chroma_at,writePair]
  split_ifs <;> rfl

theorem tint_split (h : i ≠ j) (k : Key R) :
    tint k = (∏ l ∈ (univ.erase i).erase j, hue (k l)) * (hue (k i) * hue (k j)) := by
  unfold tint
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ring

theorem tint_write (h : i ≠ j) (k : Key R) (a b : Color) :
    tint (writePair k i j a b) =
      (∏ l ∈ (univ.erase i).erase j, hue (k l)) * (hue a * hue b) := by
  rw [tint_split h]
  congr 1
  · refine prod_congr rfl fun l hl => ?_
    simp [writePair,(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]
  simp [writePair,h.symm]

theorem paint_edge (h : i ≠ j) (x : Poly R) :
    paint (edge i j x) = edge i j (paint x) := by
  induction x using induction_on with
  | sum f h' => simp only [map_sum,h']
  | scale c z h' => simp only [map_smul,h']
  | basis k =>
    rw [paint_ket,map_smul,edge_ket, edge_ket,edgeCol,edgeCol,map_smul,
      smul_comm (tint k), Finset.smul_sum,map_sum]
    congr 1
    refine Fintype.sum_equiv cycle3 _ _ fun a => ?_
    rw [map_sum,Finset.smul_sum]
    refine Fintype.sum_equiv cycle3 _ _ fun b => ?_
    rw [map_smul,paint_ket,chroma_write,tint_write h,tint_split h,
      smul_smul,smul_smul]
    congr 1
    rw [chroma_at,chroma_at]
    linear_combination (∏ l ∈ (univ.erase i).erase j, hue (k l)) * hue_coupling (k i) (k j) a b

theorem paint_number (x : Poly R) : paint (number x) = number (paint x) := by
  simp only [number_eq,map_sum,paint_hit]

theorem paint_tilt (z : ℝ) (x : Poly R) : paint (tilt z x) = tilt z (paint x) := by
  ext k
  obtain ⟨k,rfl⟩ := chroma.surjective k
  simp only [paint_coeff,tilt_apply,size,occ_chroma]
  ring

open Translation
variable {n : ℕ} {g t : ℝ}

theorem paint_plane (x : BellVec n) : paint (inPlane n x) = inPlane n (paint x) := by
  simp only [inPlane,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,paint_edge (site_ne _ _)]

theorem branch_of_equation (hg : 0 < g) {u : SpinVec n} (hu : Ground (box n g) u)
    {x : BellVec n} (hx : x 0 = 1) (he : Equation (inPlane n) g⁻¹ x (offsetEnergy n g u)) :
    x = branch n g⁻¹ := by
  let v := decode x
  let c := (2 : ℂ)^Fintype.card (Rung n)
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hv : encode v = c • x := encode_decode _
  have hp : path n g⁻¹ v = offsetEnergy n g u • v := by
    apply encode_injective
    rw [encode_path,map_smul,hv,map_smul,map_smul,smul_comm ((g⁻¹:ℝ):ℂ),
      ← smul_add,he,smul_comm]
  have hm : Minimizes (P := box n g) (energy (box n g) u) v := by
    have hh : excitation (box n g) u *ᵥ v = 0 := by
      funext σ
      have hh' := congrFun hp σ
      erw [path_apply hg v,Pi.smul_apply,smul_eq_mul,offsetEnergy] at hh'
      have ht : ((g⁻¹:ℝ):ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hg).ne'
      apply mul_left_cancel₀ ht
      erw [Pi.zero_apply,mul_zero,Ward.excitation_apply (box n g) u v σ]
      linear_combination hh'
    have h := Ward.excitation_residue (box n g) u v
    rw [hh] at h
    simp [pairing] at h
    unfold Minimizes
    linarith
  obtain ⟨z,hz⟩ := box_line hg.le hu v hm
  have he' : c • x = z • encode u := by rw [← hv,hz]; exact map_smul encode z u
  have hz' : c = z * encode u 0 := by
    have hw := congrArg (fun v : BellVec n => v 0) he'
    simpa [hx] using hw
  apply smul_right_injective _ hc
  change c • x = c • branch n g⁻¹
  rw [he',branch_ground hg (u:=u) hu,normalize,smul_smul,hz',mul_assoc]
  have h₀ : encode u 0 ≠ 0 := by intro h0; rw [h0,mul_zero] at hz'; exact hc hz'
  rw [mul_inv_cancel₀ h₀,mul_one]

theorem paint_scaled (z : ℝ) (n : ℕ) (ht : 0 ≤ t) : paint (scaled z n t) = scaled z n t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨u,hu⟩ := exists_ground (box n t⁻¹)
  have he := branch_equation (inv_pos.mpr h) (n:=n) (u:=u) hu
  rw [scaled,paint_tilt]
  congr 1
  rw [← inv_inv t]
  refine branch_of_equation (inv_pos.mpr h) hu (by simp [branch_vac n ht]) ?_
  rw [Equation,← paint_number,← paint_plane,← map_smul,← map_add,he,map_smul]

theorem paint_single (i j : Rung n) (z : ℝ) (ht : 0 ≤ t) :
    paint (single i j (scaled z n t)) = single i j (scaled z n t) := by
  rw [single, away_eq, map_sub,paint_hit,paint_activity,paint_scaled z n ht]

end Bilayer.Triplet
