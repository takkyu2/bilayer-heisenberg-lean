module

public import Bilayer.Cluster.Tile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The reduced Gram matrix of one occupied rung -/

def frame (i : R) (f : Color → Poly R) := ∑ a ∈ colors, tile i a * f a

variable {a b : Color} {i j : R} {x y : Poly R} {M : Finset R}

theorem form_frame (i : R) (f g : Color → Poly R)
    (hg : ∀ a ∈ colors, Clear i (g a)) :
    form (frame i f) (frame i g) = ∑ a ∈ colors, form (f a) (g a) := by
  rw [frame,frame,form_sum_left]
  refine sum_congr rfl fun a ha => ?_
  rw [form_sum_right,sum_eq_single_of_mem a ha]
  · rw [form_tile i (mem_colors.mp ha) (mem_colors.mp ha) _ (hg a ha),ite_eq_left rfl]
  intro b hb he
  rw [form_tile i (mem_colors.mp ha) (mem_colors.mp hb) _ (hg b hb),ite_eq_right he]

theorem amp_frame (i : R) (f : Color → Poly R)
    (hg : ∀ a ∈ colors, Clear i (f a)) :
    amp (frame i f)^2 = ∑ a ∈ colors, amp (f a)^2 := by
  rw [amp_sq_eq,form_frame i f f hg,Complex.re_sum]
  exact sum_congr rfl fun _ _ => (amp_sq_eq _).symm

theorem amp_slices (hi : Filled i x) :
    (∑ a ∈ colors, amp (slice i a x)^2) = amp x ^ 2 := by
  rw [← amp_frame i _ (fun _ _ => clear_slice _ _ _)]
  rw [frame,← hit_tiles,hi]

theorem form_slice_zero (hx : EvenColors x) (ha : a ≠ 0) (hb : b ≠ 0) (he : a ≠ b)
    (i : R) : form (slice i a x) (slice i b x) = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases h : x (update k i a) = 0 ∨ x (update k i b) = 0
  · rcases h with h|h <;> simp [slice_apply,h]
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  have hv := hx.sign a h₁
  have hw := hx.sign a h₂
  have hf (c : Color) : signOf a (update k i c) =
      (∏ l ∈ univ.erase i, flipAt a (k l)) * flipAt a c := by
    rw [signOf,← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun l hl => by rw [update_of_ne (mem_erase.mp hl).1]
    rw [update_self]
  rw [hf,show flipAt a a = -1 by simp [flipAt,ha],mul_neg_one] at hv
  rw [hf,show flipAt a b = 1 by simp [flipAt,hb,Ne.symm he],mul_one] at hw
  rw [hw] at hv
  norm_num at hv

theorem cycle_slice_sq (hx : paint x = x) (i : R) (a : Color) :
    amp (slice i (cycle3 a) x)^2 = amp (slice i a x)^2 := by
  rw [amp_sq,amp_sq]
  symm
  refine Fintype.sum_equiv chroma _ _ fun k => ?_
  have he : update (chroma k) i (cycle3 a) = chroma (update k i a) := by
    funext l
    by_cases hl : l = i <;> simp [hl,chroma_at]
  have h := paint_coeff x (update k i a)
  rw [hx] at h
  simp only [slice_apply,chroma_at,cycle3_eq_zero,he,h]
  split <;> simp

theorem amp_slice (hx : paint x = x) (hi : Filled i x) (ha : a ≠ 0) :
    amp (slice i a x)^2 = amp x ^ 2 / 3 := by
  have h := amp_slices hi
  rw [show colors = {1,2,3} from by decide +kernel] at h
  norm_num [Color] at h
  have h₁ : amp (slice i 2 x)^2 = amp (slice i 1 x)^2 := cycle_slice_sq hx i 1
  have h₂ : amp (slice i 3 x)^2 = amp (slice i 2 x)^2 := cycle_slice_sq hx i 2
  fin_cases a <;> norm_num [Color] at * <;> linarith

theorem paint_slab (hx : paint x = x) (M : Finset R) : paint (slab M x) = slab M x := by
  ext k
  obtain ⟨k,rfl⟩ := chroma.surjective k
  have h := paint_coeff x k
  rw [hx] at h
  simp only [paint_coeff,slab_apply,h,occ_chroma,mul_ite,mul_zero]

end Bilayer.Triplet.Cluster
