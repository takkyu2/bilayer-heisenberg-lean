module

public import Bilayer.Spin.Row

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # The star estimate for the magnetic basis -/

def bound (d : ℕ) : ℝ := limit d / (1000:ℝ)

theorem test_row (hi : i ∉ D) (hd : D.card ≤ 4) (hk : k i ≠ 0)
    (hD : ∀ j ∈ D, k j ≠ 0) :
    ∑ j ∈ D, ∑ l, ‖entry i j k l‖ * weight i D l ≤ bound D.card * weight i D k := by
  have ht (f : Color → ℕ) :
      ((D.toList.map k).map f).sum = ∑ j ∈ D, f (k j) := by
    rw [List.map_map,← List.sum_toFinset _ D.nodup_toList,toList_toFinset]
    rfl
  have h₁ : ∀ b ∈ D.toList.map k, b ≠ 0 := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact hD j (by simpa using hj)
  have h₂ := measured _ hk _ h₁ (by simpa using hd)
  dsimp only at h₂
  rw [ht chip,ht,List.length_map,length_toList] at h₂
  rw [sum_congr (s₁:=D) rfl (fun j hj => local_row hi hj k),← Nat.cast_sum,bound,weight]
  have h : (1000:ℝ) * (↑(∑ j ∈ D, row (k i) (k j) (code D k)):ℝ) ≤
      (limit D.card:ℝ) * wager (k i) (code D k) := by exact_mod_cast h₂
  linarith

theorem bond_bound (hi : i ∉ D) (hd : D.card ≤ 4) (hx : Lies M x)
    (hi' : i ∈ M) (hs : D ⊆ M) :
    ∑ j ∈ D, (bond i j x x).re ≤ bound D.card * amp x^2 := by
  simp only [bond_vec]
  rw [← parseval x]
  refine sum_schur D (entry i) _ (weight i D) (fun j _ => entry_symm i j)
    (weight_pos i D) (B:=bound D.card) ?_
  intro k hk
  have he : occ k = M := by_contra fun hn => hk (outside_support hx hn)
  subst M
  exact test_row hi hd (mem_occ.mp hi') (fun _ hj => mem_occ.mp (hs hj))

def lambda (d : ℕ) := bound d / 2 - d

theorem spin_one_star (hi : i ∉ D) (hd : D.card ≤ 4) (hx : Lies M x)
    (hi' : i ∈ M) (hs : D ⊆ M) :
    -(form (∑ j ∈ D, scatt i j x) x).re +
      (1/2)*∑ j ∈ D, amp (tracePair i j x)^2 ≤ lambda D.card * amp x^2 := by
  have he := bond_bound hi hd hx hi' hs
  have h₁ (j : R) : (bond i j x x).re =
      2*amp x^2 - 2*(form (scatt i j x) x).re + amp (tracePair i j x)^2 := by
    have hz (v w : Poly R) : form (v-w) x = form v x - form w x := by
      simp [form,sub_mul,sum_sub_distrib]
    rw [bond,scatt_apply,hz,form_trace,amp_sq_eq,amp_sq_eq]
    norm_num [Complex.mul_re]
    ring
  simp only [h₁,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at he
  rw [lambda,form_sum_left,Complex.re_sum]
  linarith only [he]

end Bilayer.Triplet.Cluster.Spin
