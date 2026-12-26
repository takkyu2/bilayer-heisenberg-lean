module

public import Bilayer.Paths.Profile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Non-returning walks and the five chosen paths -/

def branch (j h : Rung n) := (first h j).image fun k => (h,k)
def walks (j : Rung n) := (links j).biUnion (branch j)
def forks (i j : Rung n) := (second i j).image fun k => (Corner.diag i j k,k)
def picked (i j : Rung n) := branch j i ∪ forks i j

theorem branches (j : Rung n) : (↑(links j) : Set _).PairwiseDisjoint (branch j) := by
  intro a _ b _ h
  refine disjoint_left.mpr ?_
  rintro x hx hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,_,he⟩ := mem_image.mp hy
  exact h (congrArg Prod.fst he.symm)

theorem walks_card (hn : 0 < n) (j : Rung n) : (walks j).card = 12 := by
  have h (i : Rung n) (hi : i ∈ links j) : (branch j i).card = 3 := by
    rw [branch,card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]
    exact (counts hn (link_symm hi)).1
  rw [walks,card_biUnion (branches j),sum_congr rfl h,sum_const,link_count hn]
  decide

theorem forks_disjoint (i j : Rung n) : Disjoint (branch j i) (forks i j) := by
  refine disjoint_left.mpr ?_
  rintro x hx hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,he⟩ := mem_image.mp hy
  have h : j-i+l = i := congrArg Prod.fst he
  exact (mem_erase.mp hl).1 (show l = acrossSite i j by
    unfold acrossSite; calc
      l = (j-i+l)+i-j := by abel
      _ = _ := by rw [h])

theorem picked_card (hn : 0 < n) (hj : j ∈ links i) : (picked i j).card = 5 := by
  rw [picked,card_union_of_disjoint (forks_disjoint i j),branch,forks,
    card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),
    card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),
    (counts hn hj).1,(counts hn hj).2]

theorem chosen (hj : j ∈ links i) : picked i j ⊆ walks j := by
  apply union_subset
  · exact subset_biUnion_of_mem _ (link_symm hj)
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_erase.mp (mem_erase.mp hk).2
  refine mem_biUnion.mpr ⟨_,diag_link j h₂,mem_image.mpr ⟨k,mem_erase.mpr ⟨h₁,?_⟩,rfl⟩⟩
  rw [diag_swap]
  exact link_symm (diag_link k hj)

end Bilayer.Triplet.Cluster.Paths
