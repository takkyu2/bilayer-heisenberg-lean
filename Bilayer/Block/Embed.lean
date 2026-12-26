module

public import Bilayer.Block.Plan

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Tensoring with the identity outside an embedded patch -/

variable {T : Period} (ι : Site P ↪ Site T)

def put (τ : Config T) (σ : Config P) : Config T := Function.extend ι σ τ

@[simp] theorem put_in (τ : Config T) (σ : Config P) (i : Site P) :
    put ι τ σ (ι i) = σ i := ι.injective.extend_apply σ τ i

theorem put_out (τ : Config T) (σ : Config P) {i : Site T} (hi : i ∉ Set.range ι) :
    put ι τ σ i = τ i := Function.extend_apply' σ τ _ hi

def splice (x : Config T × Config P) : Config T × Config P := (put ι x.1 x.2,x.1 ∘ ι)

theorem splice_self : Function.Involutive (splice ι) := by
  rintro ⟨τ,σ⟩
  refine Prod.ext ?_ ?_
  · change put ι (put ι τ σ) (τ ∘ ι) = τ
    ext i
    by_cases h : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := h
      rw [put_in]; rfl
    rw [put_out _ _ _ h,put_out _ _ _ h]
  · exact funext (put_in ι τ σ)

theorem total_put (f : Config T → ℝ) : (∑ τ, ∑ σ, f (put ι τ σ)) =
    Fintype.card (Config P) * ∑ τ, f τ := by
  let e := (splice_self ι).toPerm
  have h := Equiv.sum_comp e (fun x => f x.1)
  change (∑ x : Config T × Config P, f (put ι x.1 x.2)) = _ at h
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,←mul_sum] using h

theorem put_pre (e : Motion P) (τ : Config T) (σ : Config P) :
    pre (e.viaEmbedding ι) (put ι τ σ) = put ι τ (pre e σ) := by
  ext i
  simp only [pre_apply,Function.comp_apply]
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j,rfl⟩ := hi
    simp [Equiv.Perm.viaEmbedding_apply]
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi,put_out _ _ _ hi,put_out _ _ _ hi]

def embed (L : Plan P) : Plan T :=
  L.map fun t => (t.1,t.2.viaEmbedding ι)

theorem embed_act (L : Plan P) (v : Wave T) (τ : Config T) (σ : Config P) :
    (realize (embed ι L) *ᵥ v) (put ι τ σ) = (realize L *ᵥ (v ∘ put ι τ)) σ := by
  induction L with
  | nil => simp [embed,realize]
  | cons t l ih =>
    rcases t with ⟨a,e⟩
    change (realize ((a,e.viaEmbedding ι)::embed ι l) *ᵥ v) _ = _
    rw [realize,realize,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
      Matrix.smul_mulVec,motion_mul,motion_mul,Pi.add_apply,Pi.add_apply,ih]
    simp only [Pi.smul_apply,Function.comp_apply,put_pre]

def score (L : Plan P) (v : Wave P) := prodR v (realize L *ᵥ v)

theorem embed_nonneg {L : Plan P} (hp : PositiveAtZero (realize L)) (v : Wave T) :
    0 ≤ score (embed ι L) v := by
  have hc : (0:ℝ) < Fintype.card (Config P) := by positivity
  apply nonneg_of_mul_nonneg_right _ hc
  simp only [score,prodR,pairing,Complex.re_sum]
  rw [← total_put ι (fun τ => (conj (v τ) * (realize (embed ι L) *ᵥ v) τ).re)]
  refine sum_nonneg fun τ _ => ?_
  have h := plan_positive hp (v ∘ put ι τ)
  simp only [pairing,Complex.re_sum] at h
  simp only [embed_act]
  exact h

end Bilayer.Block
