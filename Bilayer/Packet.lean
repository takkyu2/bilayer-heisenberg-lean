module

public import Bilayer.Drive

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-! # Local packets and their overlap on the torus -/

def place (P : Period) (F : Finset Cell) (f : Cell → ℝ) (r : Cells P) : ℝ :=
  ∑ x ∈ F, if q P x = r then f x else 0

def spanSet (F : Finset Cell) (t : Cell) := F ∪ moved t F
def common (F : Finset Cell) (t : Cell) := moved t F ∩ F

variable {F : Finset Cell} {t : Cell} {f : Cell → ℝ}

theorem mem_moved {x : Cell} : x ∈ moved t F ↔ x-t ∈ F := by
  simp only [moved,Finset.mem_map,Equiv.coe_toEmbedding,Equiv.coe_addLeft]
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa using hy
  · exact fun h => ⟨x-t,h,add_sub_cancel _ _⟩

theorem span_left : F ⊆ spanSet F t := subset_union_left

theorem span_next {x : Cell} (hx : x ∈ F) : t+x ∈ spanSet F t :=
  mem_union_right _ (mem_moved.mpr (by simpa using hx))

theorem place_is (hi : Set.InjOn (q P) F) (f : Cell → ℝ) {x : Cell} (hx : x ∈ F) :
    place P F f (q P x) = f x := by
  rw [place,sum_eq_single_of_mem x hx,ite_eq_left rfl]
  intro y hy h
  exact ite_eq_right (fun e => h (hi hy hx e))

theorem place_out (f : Cell → ℝ) {r : Cells P} (hr : r ∉ F.image (q P)) :
    place P F f r = 0 := by
  exact sum_eq_zero fun x hx => ite_eq_right (fun e => hr (mem_image.mpr ⟨x,hx,e⟩))

theorem place_pred (hi : Set.InjOn (q P) (spanSet F t))
    (f : Cell → ℝ) {x : Cell} (hx : x ∈ F) :
    place P F f (q P x-q P t) = if x-t ∈ F then f (x-t) else 0 := by
  split
  next h =>
    rw [← map_sub]
    exact place_is (hi.mono span_left) f h
  next h =>
    apply place_out
    rintro he
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    have e : q P (t+y) = q P x := by rw [map_add,he,add_sub_cancel]
    have e' := hi (span_next hy) (span_left hx) e
    apply h
    simpa [← e'] using hy

theorem supported_place (P : Period) (f : Cell → ℝ) (F : Finset Cell) (t : Cell) :
    Supported (flat P (place P F f)) ((spanSet F t).image (q P)) := by
  intro i hi
  by_contra hn
  exact hi (place_out f (fun h => hn (image_mono (q P) span_left h)))

theorem supported_diff (P : Period) (f : Cell → ℝ) (F : Finset Cell) (t : Cell) :
    Supported (alt P (diff (q P t) (place P F f))) ((spanSet F t).image (q P)) := by
  intro i hi
  by_contra hn
  have h₁ : i.1 ∉ F.image (q P) := fun h => hn (image_mono (q P) span_left h)
  have h₂ : i.1-q P t ∉ F.image (q P) := by
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    exact hn (mem_image.mpr ⟨t+y,span_next hy,by rw [map_add,he,add_sub_cancel]⟩)
  exact hi (by simp [alt,diff,place_out f h₁,place_out f h₂])

theorem place_sum {M : Type} [AddCommMonoid M] (hi : Set.InjOn (q P) F)
    (f : Cell → ℝ) (b : Cells P → ℝ → M) (hz : ∀ r, b r 0 = 0) :
    (∑ r, b r (place P F f r)) = ∑ x ∈ F, b (q P x) (f x) := by
  rw [← sum_subset (subset_univ (F.image (q P))) (fun r _ hr => by rw [place_out f hr,hz]),
    sum_image hi]
  exact sum_congr rfl fun x hx => by rw [place_is hi f hx]

theorem place_abs (hi : Set.InjOn (q P) F)
    (h : ∀ x, |f x| ≤ 1) : ∑ r, |place P F f r| ≤ F.card := by
  rw [place_sum hi f (fun _ x => |x|) (by simp)]
  simpa using sum_le_sum (s:=F) fun x _ => h x

theorem overlap_sum (hi : Set.InjOn (q P) (spanSet F t)) (f h : Cell → ℝ)
    (c : Cells P → ℝ) :
    (∑ r, place P F f r * place P F h (r-q P t) * c r) =
      ∑ x ∈ common F t, f x * h (x-t) * c (q P x) := by
  rw [place_sum (hi.mono span_left) f (fun r z => z * place P F h (r-q P t) * c r)
    (by simp)]
  have he : common F t = F.filter (fun x => x-t ∈ F) := by
    ext x
    simp only [common,mem_inter,mem_filter,mem_moved,and_comm]
  rw [he,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  rw [place_pred hi h hx]
  split <;> simp

theorem common_ratio (t : Cell) :
    Tendsto (fun m => ((common (square m) t).card : ℝ) / (square m).card)
      atTop (𝓝 1) := by
  have he := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (square_folner.2 t)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with m
  have hc : 0 < ((square m).card : ℝ) := by exact_mod_cast card_pos.mpr (square_nonempty m)
  have h : ((common (square m) t).card : ℝ) + (moved t (square m) \ square m).card =
      (square m).card := by
    exact_mod_cast (card_inter_add_card_sdiff (moved t (square m)) (square m)).trans
      (card_map _)
  rw [sub_eq_iff_eq_add,← add_div]
  exact (div_eq_of_eq_mul hc.ne' (by rw [one_mul]; exact h)).symm

end Bilayer.Response
