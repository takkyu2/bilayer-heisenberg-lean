module

public import Bilayer.Block.Embed
public import Bilayer.Dynamic.Linear

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Two (possibly trivial) transpositions as one integer instruction -/

abbrev Word4 (α : Type) := α × α × α × α

def remap {α β : Type} (ι : α → β) (w : Word4 α) : Word4 β :=
  (ι w.1,ι w.2.1,ι w.2.2.1,ι w.2.2.2)

def exchange2 {α : Type} [DecidableEq α] (w : Word4 α) : Equiv.Perm α :=
  Equiv.swap w.1 w.2.1 * Equiv.swap w.2.2.1 w.2.2.2

theorem swap_lift {α β : Type} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (i j : α) : (Equiv.swap i j).viaEmbedding ι = Equiv.swap (ι i) (ι j) := by
  ext b
  by_cases hb : b ∈ Set.range ι
  · obtain ⟨a,rfl⟩ := hb
    rw [Equiv.Perm.viaEmbedding_apply]
    simp [Equiv.swap_apply_def,apply_ite ι]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hb,Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hb ⟨i,h.symm⟩
    · exact fun h => hb ⟨j,h.symm⟩

theorem exchange2_lift {α β : Type} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (w : Word4 α) :
    (exchange2 w).viaEmbedding ι = exchange2 (remap ι w) := by
  rw [← Equiv.Perm.viaEmbeddingHom_apply,exchange2,map_mul]
  simp only [Equiv.Perm.viaEmbeddingHom_apply,swap_lift,exchange2,remap]

def weight (v : Wave P) (w : Word4 (Site P)) :=
  prodR v (v ∘ pre (exchange2 w))

theorem weight_eq (v : Wave P) (i j k l : Site P) :
    weight v (i,j,k,l) = prodR v (perm i j (perm k l v)) := rfl

theorem perm_same (i : Site P) (v : Wave P) : perm i i v = v := by
  ext σ
  change v (σ ∘ Equiv.swap i i) = v σ
  simp

theorem double_perm (v : Wave P) {i j : Site P} (h : i ≠ j) :
    2 * prodR v (perm i j v) = oneD v i j + mass v := by
  simp only [oneD,avg,scalar_swap h,LinearMap.sub_apply,LinearMap.add_apply,
    one_apply_eq_self,sub_right,add_right,prodR_self]
  ring

theorem double_pair (v : Wave P) {i j k l : Site P} (hi : i ≠ j) (hk : k ≠ l) :
    4 * prodR v (perm i j (perm k l v)) =
      twoD v i j k l + oneD v i j + oneD v k l + mass v := by
  simp only [twoD_mul,oneD,avg,scalar_swap hi,scalar_swap hk,mul_apply_eq_comp,
    LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,map_add,map_sub,sub_right,
    add_right,prodR_self]
  ring

theorem quadruple (v : Wave P) (hv : mass v = 1) (i j k l : Site P) :
    4 * weight v (i,j,k,l) =
    if i=j then (if k=l then 4 else 2*(oneD v k l+1))
    else if k=l then 2*(oneD v i j+1)
    else twoD v i j k l + oneD v i j + oneD v k l + 1 := by
  rw [weight_eq]
  split
  next hij =>
    subst j
    rw [perm_same]
    split
    next h => subst l; rw [perm_same,prodR_self,hv,mul_one]
    next h => linarith only [double_perm v h,hv]
  next hij =>
    split
    next h => subst l; rw [perm_same]; linarith only [double_perm v hij,hv]
    next h => rw [double_pair v hij h,hv]

def lin (w : Word4 Addr) : Lin :=
  let (i,j,k,l) := w
  if i=j then (if k=l then Lin.c 0 4 else Lin.mul 2 (Lin.s k l ++ Lin.c 0))
  else if k=l then Lin.mul 2 (Lin.s i j ++ Lin.c 0)
  else Lin.f i j k l ++ Lin.s i j ++ Lin.s k l ++ Lin.c 0

end Bilayer.Block
