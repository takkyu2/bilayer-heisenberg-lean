module

public import Bilayer.Order.Gates

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


def base (P : Period) : Config P := Prod.snd
def vacuum (P : Period) : Wave P := fun σ => if σ = base P then 1 else 0

theorem vacuum_mass (P : Period) : mass (vacuum P) = 1 := by
  simp [mass,vacuum,apply_ite]

theorem X_vacuum (i : Site P) :
    X i (vacuum P) = (spin i.2 : ℂ) • vacuum P := by
  funext σ
  by_cases h : σ = base P <;> simp [X_apply,vacuum,h]; rfl

theorem vacuum_avg (A : Op P) : avg (vacuum P) A = (A (vacuum P) (base P)).re := by
  simp only [avg,prodR,pairing,show ∀ σ, conj (vacuum P σ) = if σ = base P then 1 else 0
    from fun σ => by simp [vacuum,apply_ite]]
  simp

theorem X_vac (i : Site P) : avg (vacuum P) (X i) = spin i.2 := by
  rw [avg,X_vacuum,prodR_scale,prodR_self,vacuum_mass,mul_one]

theorem cancel_X {v : Wave P} {A : Op P} {i : Site P} (h : Anti (X i) A)
    (hv : X i v = (spin i.2 : ℂ) • v) : avg v A = 0 := by
  have h₁ : prodR (X i v) (A v) = spin i.2 * avg v A := by
    rw [hv,scale_left,avg]
  have h₂ : prodR (X i v) (A v) = -(spin i.2 * avg v A) := by
    rw [X_adj,← mul_apply_eq_comp,show X i * A = -(A * X i) from h,LinearMap.neg_apply,
      mul_apply_eq_comp,hv,map_smul,← neg_smul,← Complex.ofReal_neg,prodR_scale,neg_mul,avg]
  have : spin i.2 * avg v A = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (by cases i.2 <;> norm_num [spin])

variable (x : Link P → Angle)
def circuit (s : Finset (Link P)) : Op P :=
  s.noncommProd (fun e => gate (x e) e) (fun _ _ _ _ _ => gate_gate ..)

def trial (s : Finset (Link P)) : Wave P := circuit x s (vacuum P)

@[simp] theorem trial_empty : trial x ∅ = vacuum P := by
  have h : circuit x ∅ = 1 := Finset.noncommProd_empty ..
  rw [trial,h,one_apply_eq_self]

theorem trial_add {s : Finset (Link P)} {e : Link P} (he : e ∉ s) :
    trial x (insert e s) = gate (x e) e (trial x s) := by
  have h : circuit x (insert e s) = gate (x e) e * circuit x s :=
    noncommProd_insert_of_notMem s e (fun d => gate (x d) d) (fun _ _ _ _ _ => gate_gate ..) he
  rw [trial,h,mul_apply_eq_comp,trial]

theorem trial_mass (s : Finset (Link P)) : mass (trial x s) = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [trial_empty,vacuum_mass]
  | @insert a s ha ih => rw [trial_add x ha,gate_mass,ih]

theorem trial_X {i : Site P} {s : Finset (Link P)}
    (h : ∀ f ∈ s, Commute (X i) (K f)) :
    X i (trial x s) = (spin i.2 : ℂ) • trial x s := by
  induction s using Finset.induction_on with
  | empty => rw [trial_empty,X_vacuum]
  | @insert a s ha ih =>
    rw [trial_add x ha,← mul_apply_eq_comp,(gate_comm _ (h _ (mem_insert_self ..))).eq,
      mul_apply_eq_comp,ih (fun f hf => h _ (mem_insert_of_mem hf)),map_smul]

theorem strip {A : Op P} {s t : Finset (Link P)} (hs : s ⊆ t)
    (h : ∀ f ∈ t, f ∉ s → Commute A (K f)) :
    avg (trial x t) A = avg (trial x s) A := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h' : t ⊆ s
    · rw [Subset.antisymm h' hs]
    obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp h'
    have h₁ : a ∈ t := ha
    have h₂ : a ∉ s := hna
    have hu := trial_add x (notMem_erase a t)
    rw [insert_erase h₁] at hu
    rw [hu,gate_free _ (h _ h₁ h₂)]
    exact ih _ (erase_ssubset h₁) (subset_erase.mpr ⟨hs,h₂⟩)
      (fun f hf => h _ (mem_of_mem_erase hf))

/-- Anticommuting bonds, each with its own exposed spin.
The central bond e is retained until the last step. -/
theorem peel {A : Op P} {s : Finset (Link P)} {e : Link P} (he : e ∉ s)
    (h : ∀ f ∈ s, Anti A (K f) ∧ ∃ i,
      Commute (X i) A ∧ Anti (X i) (K f) ∧
      ∀ r ∈ insert e s, r ≠ f → Commute (X i) (K r)) :
    avg (trial x (insert e s)) A =
      (∏ f ∈ s, (x f).c) * avg (gate (x e) e (vacuum P)) A := by
  induction s using Finset.induction_on with
  | empty => rw [trial_add x he,trial_empty,prod_empty,one_mul]
  | @insert f s hf ih =>
    obtain ⟨ha,i,hi,hi',hr⟩ := h f (mem_insert_self ..)
    have ef : e ≠ f := fun h' => he (mem_insert.mpr (.inl h'))
    have hf' : f ∉ insert e s := by simp [hf,Ne.symm ef]
    have hi'' := trial_X x (s:=insert e s) (i:=i) (fun r h' =>
      hr _ (insert_subset_insert e (subset_insert f s) h') (fun h'' => hf' (h'' ▸ h')))
    have hz := cancel_X (hi'.symm.right hi.symm).symm hi''
    rw [insert_comm,trial_add x hf',gate_cross _ ha,hz,mul_zero,sub_zero,prod_insert hf,
      ih (fun h' => he (mem_insert_of_mem h')) (by
        intro r hr'
        obtain ⟨h₁,j,h₂,h₃,h₄⟩ := h r (mem_insert_of_mem hr')
        exact ⟨h₁,j,h₂,h₃,fun d hd => h₄ _ (insert_subset_insert e (subset_insert f s) hd)⟩),
      mul_assoc]

end Bilayer.Order
