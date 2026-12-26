module

public import Bilayer.Remesh.Fees

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

variable {C : Chart} {F G : Grid}

theorem rescale (hm : 0 < m) (hn : 0 < n) (a : Bool) (i : ℕ) :
    point n a i = ((m:ℝ)/n) * point m a i := by
  unfold point
  field_simp

theorem transfer (hM : Eligible M) (hF : OnGrid n (screen (program C)) M 1 F)
    (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < d) (hd' : d ≤ 1/2)
    (hu : 1-d/8 ≤ (m:ℝ)/n) (ht : (1-(m:ℝ)/n)*totalSlope ≤ d/1000)
    (hb : (1-(m:ℝ)/n)*bound C ≤ d) :
    ∃ G, OnGrid m (screen (program C)) (interpolated d M) 1 G ∧
      ∀ a b i j, i < m → j < m → (1-d)*F a b i j ≤ G a b i j +
        d*(30/max (point n a i) (point n b j) + overhead C) := by
  have hn := hm.trans_le hmn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (m:ℝ)/n := by positivity
  have hr : (m:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨hp.le,(div_le_one hn').mpr (by exact_mod_cast hmn)⟩
  have h (a b : Bool) (i j : ℕ) (hi : i < m) (hj : j < m) :
      ∃ v : Law, Sound (interpolated d M) 1 (point m a i) (point m b j) v ∧
        (1-d)*F a b i j ≤
          offPeak (screen (program C) (point m a i) (point m b j)) (point m a i) (point m b j) v +
          d*(30/max (point n a i) (point n b j) + overhead C) := by
    obtain ⟨w,hw,he⟩ := hF a b i j (hi.trans_le hmn) (hj.trans_le hmn)
    have hx := point_mem a hi
    have hy := point_mem b hj
    have hs := small_of_tight hM hx hy hr.2 hd hd' ht
    rw [he]
    simp only [rescale hm hn] at hw ⊢
    exact ⟨_,replace_sound hx hy hr hd hd' hu hs hw,fee_mix hx hy hr hp hw hd hd' hb hs⟩
  choose! V hv he using h
  refine ⟨fun a b i j => offPeak (screen (program C) (point m a i) (point m b j))
    (point m a i) (point m b j) (V a b i j),?_,he⟩
  exact fun a b i j hi hj => ⟨V a b i j,hv a b i j hi hj,rfl⟩

theorem within (h : ∀ a b i j, i < m → j < m → (1-d)*F a b i j ≤ G a b i j +
        d*(30/max (point n a i) (point n b j) + overhead C))
    (hd : 0 ≤ d) (hn : 0 < n) :
    (1-d)*area m F ≤ area m G + 4*d*(120*n*m + overhead C*(m:ℝ)^2) := by
  have hh (a b : Bool) :
      (1-d)*(∑ i ∈ range m, ∑ j ∈ range m, F a b i j) ≤
      (∑ i ∈ range m, ∑ j ∈ range m, G a b i j) + d*(120*n*m + overhead C*(m:ℝ)^2) := by
    rw [mul_sum]
    simp only [mul_sum]
    refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
      h a b i j (mem_range.mp hi) (mem_range.mp hj)) ?_
    simp only [show ∀ x : ℝ, 30/x = 30*(1/x) from fun x => by ring,
      sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (low_sum hn m a b) hd]
  simp only [area,Fintype.sum_bool]
  linarith only [hh true true,hh true false,hh false true,hh false false]

end Bilayer.Remesh
