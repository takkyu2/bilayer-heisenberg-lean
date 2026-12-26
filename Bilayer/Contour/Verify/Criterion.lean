module

public import Bilayer.Contour.Verify.Stable
public import Bilayer.Contour.Column.Receipt
public import Bilayer.Stamp.Criterion
public import Bilayer.Blend.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

open Spin Corner Paths Counted Slices
open Stamp.Contour (z₀ U R V G M sharp contactV innerR)

/-! # Gap test with the loop Gram estimates and a nine-site charge -/

variable {n j m mask : ℕ} {s : Units} {c : Chart} {g : ℝ}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Use the projected estimate at the ground state -/

theorem gap_contour (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    {H : ℝ} (hG : 0 < G) (hu₀ : Domain s z₀ (1/(48*G)))
    {v' : List (ℕ × ℕ)}
    (hi : Ready c (initial c v')) (hp : Ready c L)
    (hscale : 1152*s.limit^2 = Stamp.Contour.p)
    (hrow : ∃ (e : Record) (T : Records), L = e :: T ∧ actualPaths n e ∧
      12*stake z₀ Stamp.Contour.p ≤ cash (sumPlan s (xs [e])))
    (hm : bounded m (raw (complete c v' L)))
    (hu : rate v' s.limit ≤ U) {A B : ℕ}
    (hsize : budget s m (xs L) ≤ A ∧ budget s m (ws L) ≤ B ∧
      sumPlan s (xs (L.take 1)) + budget s m (xs L.tail) ≤ A)
    (hA : cash A ≤ Stamp.Contour.a) (hB : cash B ≤ Stamp.Contour.b)
    (hf : LocalMatch k F (kernelPlan m (complete c v' L)))
    {f r' : ℕ} {rows : ℕ → Rows}
    (hl : ∀ j ≤ m, Represents c (panels (complete c v' L) (retain m mask (Slices.response m k F (complete c v' L))) j) (rows j))
    (hcharge : Blend.Billed s rows m f)
    (hr : sumPlan s (reject m mask (response' m k F (complete c v' L))) ≤ r')
    (hmin : ∀ w ∈ Set.Ioc (0:ℝ) (1/(48*G)), H + M*(U-rate v' w) ≤ (48*w)⁻¹)
    (hH : G-1/100 ≤ H)
    (he : cash (f+24*r')/24 + V*R < H*R)
    (hinner : cash (f+24*r')/24 + contactV*innerR < H*innerR)
    {L₁ L₂ : List ℕ} {h e : ℕ} {b : Stamp.Rates}
    {sc : Units} (halign : ∀ x, Domain s z₀ x → Domain sc z₀ x)
    (htop : 0 < sc.limit) (ha : Stamp.Charted n L₁ L₂)
    (h₁ : Stamp.Packets.Verified sc (Stamp.forward v' m k F (complete c v' L)) L₁ L₂ h e b)
    (h₂ : Stamp.Packets.Verified sc (Stamp.backward v' m k F (complete c v' L)) L₂ L₁ h e b)
    (h₃ : ∀ x ∈ Set.Icc (0:ℝ) s.limit, Stamp.Budget sc b e z₀ x (rate v' x) Stamp.Contour.p Stamp.Contour.a Stamp.Contour.b R Stamp.Contour.gain)
    (hg : G ≤ g) {ψ : Wave (box n g)} (hψ : Ground (box n g) ψ) :
    RayleighGap (box n g) ψ (g-sharp) := by
  obtain ⟨e,T,rfl,ho,he₀⟩ := hrow
  have hg₀ := hG.trans_le hg
  let t := (48*g)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have het : t⁻¹ = 48*g := inv_inv _
  have hg₁ : t ≤ 1/(48*G) := by
    unfold t
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity : 0 < 48*G)
      (mul_le_mul_of_nonneg_left hg (by norm_num))
  have hmax := hg₁.trans hu₀.le
  have hR : 0 < R := by norm_num [R]
  refine Stamp.Contour.stable (u:=rate v') (E:=cash (f+24*r')/24) hg hn ht het (within_expand hm) (div_nonneg (cash_nonneg _) (by norm_num)) ?_ ?_ ?_ ?_ hψ
  · have hu' := (rate_mono v' ht.le hmax).trans hu
    have ha := hmin t ⟨ht,hg₁⟩
    rw [mul_inv,het] at ha
    unfold Stamp.Contour.M Stamp.Contour.U at *
    linarith only [ha,hH,hu']
  · intro w hw
    have hr₀ := mul_le_mul_of_nonneg_right (hmin w ⟨hw.1,hw.2.trans hg₁⟩) hR.le
    linarith only [he,hr₀]
  · have h₀ := hmin t ⟨ht,hg₁⟩
    rw [mul_inv,het] at h₀
    have ht₀ : 0 < innerR := by norm_num [innerR]
    have h₁ : H + M*(U-rate v' t) ≤ g := by linarith only [h₀]
    linarith only [hinner,mul_le_mul_of_nonneg_right h₁ ht₀.le]
  intro w hw
  have ht' := hw.2.trans hmax
  have h : Domain s z₀ w := ⟨hu₀.pos,hu₀.val,hu₀.p,hu₀.qpos,hu₀.denom,hw.1.le,ht'⟩
  have ha' := (cash_mono hsize.2.2).trans hA
  rw [cash_add] at ha'
  refine ⟨⟨rate_nonneg _ hw.1.le,(rate_mono v' hw.1.le ht').trans hu⟩,
    ⟨Overlap.compatible hs hc hn h v' hp ((cash_mono hsize.1).trans hA) ((cash_mono hsize.2.1).trans hB) ha' ho hscale he₀,
      Stamp.Packets.coupon_bound hn (halign w h) htop (hi.append hp) hs hc hf ha h₁ h₂ (h₃ w ⟨hw.1.le,ht'⟩)⟩,
    Blend.error_of_bills (hi.append hp) hs hc h hw.1 ?_ hm hf hl hcharge hr⟩
  rw [mul_inv]
  ring


end Bilayer.Triplet.Cluster.Diagram.Overlap
