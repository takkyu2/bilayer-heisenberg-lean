module

public import Bilayer.Quintic.Form

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert


/-! # A first contact on the compactified half-line is a multiple root -/

open Set

theorem contact {S : Set ℝ} (hs : IsPreconnected S) (f : ℝ → Form ℝ)
    (hc : Continuous (fun p : ℝ × ℝ => (f p.1).atI p.2))
    (he : ∀ z ∈ S, 0 < (f z).k ∧ 0 < (f z).q)
    (hd : ∀ z ∈ S, ∀ t, (f z).atR t = 0 → (f z).slope t = 0 → False)
    {y : ℝ} (hy : y ∈ S) (hb : ∀ x ∈ Icc (0:ℝ) 1, 0 < (f y).atI x)
    {z : ℝ} (hz : z ∈ S) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (f z).atR t := by
  let K := Icc (0:ℝ) 1
  have hn : K.Nonempty := nonempty_Icc.mpr zero_le_one
  have hk : IsCompact K := isCompact_Icc
  let M (s : ℝ) := sInf ((f s).atI '' K)
  have hm : Continuous M := hk.continuous_sInf (f:=fun s => (f s).atI) hc
  have hi (s : ℝ) : IsCompact ((f s).atI '' K) :=
    hk.image (hc.comp (continuous_const.prodMk continuous_id))
  have at_min (s : ℝ) : ∃ r ∈ K, (f s).atI r = M s := (hi s).sInf_mem (hn.image _)
  have lower (s : ℝ) (r : ℝ) (hr : r ∈ K) : M s ≤ (f s).atI r :=
    csInf_le (hi s).bddBelow ⟨r,hr,rfl⟩
  obtain ⟨r,hr,hy'⟩ := at_min y
  have hpos : 0 < M y := hy' ▸ hb r hr
  have h : 0 < M z := by
    by_contra! h
    obtain ⟨s,hs',heq⟩ := hs.intermediate_value hz hy hm.continuousOn ⟨h,hpos.le⟩
    obtain ⟨r,hr,hsr⟩ := at_min s
    obtain ⟨k,q⟩ := he s hs'
    obtain ⟨v,hv,hv'⟩ := (f s).internal k q
      (fun x hx => heq.ge.trans (lower s x hx)) hr (hsr.trans heq)
    exact hd s hs' v hv hv'
  exact (f z).transfer ht fun x hx => h.le.trans (lower z x hx)

end Bilayer.Quintic
