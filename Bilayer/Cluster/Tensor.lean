module

public import Bilayer.Cluster.Scalar

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Disjoint supports and tensor products -/

def Lies (M : Finset R) (x : Poly R) : Prop :=
  ∀ k, x k ≠ 0 → occ k = M

variable {M N : Finset R} {x y w v : Poly R}

omit [DecidableEq R] in
theorem lies_zero (M : Finset R) : Lies M 0 := by simp [Lies]

omit [DecidableEq R] in
theorem lies_ket (k : Key R) : Lies (occ k) (ket k) := by
  intro l h
  by_cases he : l = k
  · rw [he]
  simp [he] at h

omit [DecidableEq R] in
theorem Lies.add (h : Lies M x) (h' : Lies M y) : Lies M (x+y) := by
  intro k hk
  by_cases he : x k = 0
  · exact h' k (by simpa [he] using hk)
  exact h k he

omit [DecidableEq R] in
theorem Lies.smul (h : Lies M x) (c : ℂ) : Lies M (c • x) :=
  fun k hk => h k (fun e => hk (by simp [e]))

theorem Lies.sum {ι : Type*} (s : Finset ι) (f : ι → Poly R) (h : ∀ i ∈ s, Lies M (f i)) :
    Lies M (∑ i ∈ s, f i) := by
  intro k hk
  by_contra hm
  apply hk
  rw [sum_apply]
  exact sum_eq_zero fun i hi => Classical.byContradiction fun e => hm (h i hi k e)

theorem Lies.induction {p : Poly R → Prop} (h : Lies M x)
    (basis : ∀ k, occ k = M → p (ket k))
    (sum : ∀ f : Key R → Poly R, (∀ k, p (f k)) → p (∑ k, f k))
    (zero : p 0)
    (scale : ∀ (c : ℂ) (y : Poly R), p y → p (c • y)) : p x := by
  rw [← expand x]
  refine sum _ fun k => ?_
  by_cases he : x k = 0
  · rw [he,zero_smul]; exact zero
  exact scale _ _ (basis k (h k he))

theorem Lies.mul (h : Lies M x) (h' : Lies N y) : Lies (M ∪ N) (x*y) := by
  rw [mul_expand]
  refine Lies.sum _ _ fun k _ => Lies.sum _ _ fun l _ => ?_
  by_cases he : x k = 0 ∨ y l = 0
  · rcases he with he|he <;> simp [he,lies_zero]
  rw [← h k (not_or.mp he).1,← h' l (not_or.mp he).2]
  apply Lies.smul
  unfold times
  split
  · rw [← occ_join]
    exact lies_ket _
  exact lies_zero _

theorem Lies.mul_zero (h : Lies M x) (h' : Lies N y) (hd : ¬Disjoint M N) : x*y = 0 := by
  rw [mul_expand]
  refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
  by_cases he : x k = 0 ∨ y l = 0
  · rcases he with he|he <;> simp [he]
  simp [times,h k (not_or.mp he).1,h' l (not_or.mp he).2,hd]

theorem split_join {k l m n : Key R}
    (hk : occ k = M) (hl : occ l = N) (hm : occ m = M) (hn : occ n = N) (hd : Disjoint M N) :
    k ⊔ l = m ⊔ n ↔ k = m ∧ l = n := by
  simp only [funext_iff,Pi.sup_apply]
  have aux (i : R) : (k i ⊔ l i = m i ⊔ n i) ↔ k i = m i ∧ l i = n i := by
    have off (k : Key R) (hi : i ∉ occ k) : k i = 0 := by simpa using hi
    have low (a : Color) : a ⊔ 0 = a := max_eq_left (Fin.zero_le _)
    by_cases hi : i ∈ M
    · have hni := disjoint_left.mp hd hi
      rw [off l (by rwa [hl]),off n (by rwa [hn]),low,low,and_iff_left rfl]
    rw [off k (by rwa [hk]),off m (by rwa [hm]),sup_comm 0,sup_comm 0,low,low,and_iff_right rfl]
  simp only [aux,forall_and]

theorem form_entry {k l : Key R} (hk : occ k = M) (hl : occ l = N)
    (hw : Lies M w) (hv : Lies N v) (hd : Disjoint M N) :
    form (times k l) (w*v) = w k * v l := by
  rw [mul_expand]
  simp only [form_sum_right,form_smul_right]
  rw [sum_eq_single k]
  · rw [sum_eq_single l]
    · simp [times,hk,hl,hd,form_ket]
    · intro n _ hn
      by_cases he : v n = 0
      · simp [he]
      simp [times,hk,hl,hv n he,hd,form_ket,split_join hk hl hk (hv n he) hd,Ne.symm hn]
    · simp
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases he : w m = 0 ∨ v n = 0
    · rcases he with he|he <;> simp [he]
    obtain ⟨h₁,h₂⟩ := not_or.mp he
    simp [times,hk,hl,hw m h₁,hv n h₂,hd,form_ket,split_join hk hl (hw m h₁) (hv n h₂) hd,Ne.symm hm]
  · simp

theorem form_mul (hx : Lies M x) (hy : Lies N y) (hw : Lies M w) (hv : Lies N v)
    (hd : Disjoint M N) : form (x*y) (w*v) = form x w * form y v := by
  rw [mul_expand]
  simp only [form_sum_left,form_smul_left]
  conv_rhs => unfold form; rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases he : x k = 0 ∨ y l = 0
  · rcases he with he|he <;> simp [he]
  obtain ⟨h₁,h₂⟩ := not_or.mp he
  rw [form_entry (hx k h₁) (hy l h₂) hw hv hd,map_mul]
  ring

theorem amp_mul (hx : Lies M x) (hy : Lies N y) (hd : Disjoint M N) :
    amp (x*y) = amp x * amp y := by
  have h : (amp (x*y):ℂ)^2 = ((amp x * amp y : ℝ) : ℂ)^2 := by
    rw [← form_self, form_mul hx hy hx hy hd,form_self,form_self,Complex.ofReal_mul,mul_pow]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
  exact (sq_eq_sq₀ (amp_nonneg _) (mul_nonneg (amp_nonneg _) (amp_nonneg _))).mp h

end Bilayer.Triplet.Cluster
