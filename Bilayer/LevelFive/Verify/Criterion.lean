module

public import Bilayer.LevelFive.Verify.Stable
public import Bilayer.Contour.Column.Receipt
public import Bilayer.Stamp.Criterion
public import Bilayer.Blend.Compatible
public import Bilayer.Gates.Deep.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Diagram.Compact Weighted

open Spin Corner Paths Counted Slices
open Stamp.LevelFive (z₀ U R V G M sharp contactV innerR)

/-! # Gap test with the loop Gram estimates and a nine-site charge -/

variable {n j m mask : ℕ} {s : Units} {c : Chart} {g : ℝ}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Use the projected estimate at the ground state -/

theorem gap_five (hs : limited c) (hc : c.Fits n) (hn : 0 < n)
    {H : ℝ} (hG : 0 < G) (hu₀ : Domain s z₀ (1/(48*G)))
    {v' : List (ℕ × ℕ)}
    (hi : Ready c (initial c v')) (hp : Ready c L)
    (hscale : 1152*s.limit^2 = Stamp.LevelFive.p)
    (hrow : ∃ (e : Record) (T : Records), L = e :: T ∧ actualPaths n e ∧
      12*stake z₀ Stamp.LevelFive.p ≤ cash (sumPlan s (xs [e])))
    (hm : bounded m (raw (complete c v' L)))
    (hu : rate v' s.limit ≤ U) {A B : ℕ}
    (hsize : Blend.Priced s m (xs L.tail) A ∧ Blend.Priced s m (ws L) B)
    (hA : cash (sumPlan s (xs (L.take 1))) + cash A ≤ Stamp.LevelFive.a)
    (hB : cash B ≤ Stamp.LevelFive.b)
    (hf : LocalMatch k F (kernelPlan m (complete c v' L)))
    {f r' : ℕ} {rows : ℕ → Rows}
    (hl : ∀ j ≤ m, Represents c (panels (complete c v' L) (retain m mask (Slices.response m k F (complete c v' L))) j) (rows j))
    (hcharge : Blend.Billed s rows m f)
    {K : List ℕ} (hd : Gates.allowed c K)
    (hr : sumPlan s (reject m mask (Gates.Deep.schedule K m k F (complete c v' L))) ≤ r')
    (hmin : ∀ w ∈ Set.Ioc (0:ℝ) (1/(48*G)), H + M*(U-rate v' w) ≤ (48*w)⁻¹)
    (hH : G-1/100 ≤ H)
    (he : cash (f+24*r')/24 + V*R < H*R)
    (hinner : cash (f+24*r')/24 + contactV*innerR < H*innerR)
    {L₁ L₂ : List ℕ} {h e : ℕ} {b : Stamp.Rates}
    {sc : Units} (halign : ∀ x, Domain s z₀ x → Domain sc z₀ x)
    (htop : 0 < sc.limit) (ha : Stamp.Charted n L₁ L₂)
    (h₁ : Stamp.Packets.Verified sc (Stamp.forward v' m k F (complete c v' L)) L₁ L₂ h e b)
    (h₂ : Stamp.Packets.Verified sc (Stamp.backward v' m k F (complete c v' L)) L₂ L₁ h e b)
    (h₃ : ∀ x ∈ Set.Icc (0:ℝ) s.limit, Stamp.Budget sc b e z₀ x (rate v' x) Stamp.LevelFive.p Stamp.LevelFive.a Stamp.LevelFive.b R Stamp.LevelFive.gain)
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
  refine Stamp.LevelFive.stable (u:=rate v') (E:=cash (f+24*r')/24) hg hn ht het (within_expand hm) (div_nonneg (cash_nonneg _) (by norm_num)) ?_ ?_ ?_ ?_ hψ
  · have hu' := (rate_mono v' ht.le hmax).trans hu
    have ha := hmin t ⟨ht,hg₁⟩
    rw [mul_inv,het] at ha
    unfold Stamp.LevelFive.M Stamp.LevelFive.U at *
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
  refine ⟨⟨rate_nonneg _ hw.1.le,(rate_mono v' hw.1.le ht').trans hu⟩,
    ⟨Blend.compatible hs hc hn h (hw.1.trans_le ht') v' hp hsize.1 hsize.2 hA hB ho hscale he₀,
      Stamp.Packets.coupon_bound hn (halign w h) htop (hi.append hp) hs hc hf ha h₁ h₂ (h₃ w ⟨hw.1.le,ht'⟩)⟩,
    Gates.Deep.small_error hd (hi.append hp) hs hc h hw.1 ?_ hm hf hl hcharge hr⟩
  rw [mul_inv]
  ring


end Bilayer.Triplet.Cluster.Diagram.Overlap
