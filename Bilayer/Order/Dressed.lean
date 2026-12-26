module

public import Bilayer.Order.Arms

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


def dressed {P : Period} (x : Fin 5 → Angle) : Wave P :=
  trial (fun f => x f.2) univ

theorem dressed_mass (x : Fin 5 → Angle) : mass (dressed (P:=P) x) = 1 := trial_mass _ _

theorem factor (x : Fin 5 → Angle) (h : Large P 2) {e : Link P}
    {s : Finset (Link P)} (hl : Leaves e s) {A : Op P}
    (hloc : ∀ i, i ≠ src e → i ≠ dst e → Commute (X i) A)
    (ha : ∀ f ∈ s, Anti A (K f))
    (hc : ∀ f, f ≠ e → f ∉ s → Commute A (K f)) :
    avg (dressed x) A = (∏ f ∈ s, (x f.2).c) * avg (gate (x e.2) e (vacuum P)) A := by
  have he : e ∉ s := fun he => by
    have hu := hl he
    simp [mem_A,mem_B] at hu
  rw [dressed,strip _ (subset_univ (insert e s)) (fun f _ hf => by
    rw [mem_insert,not_or] at hf; exact hc f hf.1 hf.2)]
  apply peel _ he
  intro f hf
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := leaf h hl hf
  exact ⟨ha f hf,i,hloc i h₁ h₂,h₃,h₄⟩

def others (x : Fin 5 → Angle) (p : Fin 5) := ∏ d ∈ univ.erase p, (x d).c

theorem neg_avg (v : Wave P) (A : Op P) : avg v (-A) = -avg v A := by
  simp [avg,prodR,pairing]

theorem dressed_XX (x : Fin 5 → Angle) (h : Large P 2) (e : Link P) :
    avg (dressed x) (X (src e) * X (dst e)) = -(others x e.2)^2 := by
  have hl : Leaves e (fromA e ∪ fromB e) := Subset.rfl
  have ha : ∀ f ∈ fromA e ∪ fromB e, Anti (X (src e) * X (dst e)) (K f) := by
    intro f hf
    rcases mem_union.mp hf with hf|hf
    · obtain ⟨hne,he⟩ := mem_A.mp hf
      rw [← he]
      exact (X_src _).left (miss_B fun h' => hne (link_eq h he h'.symm))
    obtain ⟨hne,he⟩ := mem_B.mp hf
    rw [← he]
    exact (X_dst _).right (miss_A fun h' => hne (link_eq h h'.symm he))
  have hc : ∀ f, f ≠ e → f ∉ fromA e ∪ fromB e → Commute (X (src e) * X (dst e)) (K f) := by
    intro f hf hn
    simp only [mem_union,mem_A,mem_B,not_or] at hn
    exact (miss_A (e:=e) (f:=f) (fun k => hn.1 ⟨hf,k.symm⟩)).mul_left (miss_B (fun k => hn.2 ⟨hf,k.symm⟩))
  rw [factor x h hl (fun _ _ _ => (X_X ..).mul_right (X_X ..)) ha hc,prod_union (AB_disjoint h e),
    fromA,fromB,arms_prod,arms_prod,gate_free _ ((X_src e).both (X_dst e)),
    avg,mul_apply_eq_comp,X_vacuum,map_smul,X_vacuum,prodR_scale,prodR_scale,prodR_self,vacuum_mass]
  simp [src,dst,spin,others,pow_two]


theorem T_anti {e f : Link P} (h : src f = src e) :
    Anti (T (src e) * T (dst e)) (K f) := by
  rw [← h]
  exact ((RT_anti _).left (T_T _ _)).symm.left
    ((R_T (across f e)).symm.mul_right (T_T _ _))

theorem R_anti {e f : Link P} (h : dst f = dst e) :
    Anti (R (src e) * R (dst e)) (K f) := by
  rw [← h]
  exact ((RT_anti _).symm.right (R_R _ _)).symm.right
    ((R_R _ _).mul_right (R_T (across e f)))

theorem TT_K (e : Link P) : (T (src e) * T (dst e)) * K e = -X (src e) := by
  unfold K
  rw [mul_assoc,← mul_assoc (T (dst e)),(R_T (across e e)).symm.eq,
    mul_assoc (R _),TT,mul_one,TR]

theorem RR_K (e : Link P) : (R (src e) * R (dst e)) * K e = -X (dst e) := by
  unfold K
  rw [mul_assoc,← mul_assoc (R (dst e)),(R_R (dst e) (src e)).eq, mul_assoc (R (src e)),
    RT,← mul_assoc,RR,op_neg_mul,one_mul]

theorem dressed_TT (x : Fin 5 → Angle) (h : Large P 2) (e : Link P) :
    avg (dressed x) (T (src e) * T (dst e)) = - (others x e.2 * (x e.2).s) := by
  have hl : Leaves e (fromA e) := subset_union_left
  have hc : ∀ f, f ≠ e → f ∉ fromA e → Commute (T (src e) * T (dst e)) (K f) := by
    intro f hf hn
    have hn' : src f ≠ src e := fun ht => hn (mem_A.mpr ⟨hf,ht⟩)
    exact ((R_T hn').symm.mul_right (T_T ..)).mul_left
      ((R_T (across f e)).symm.mul_right (T_T ..))
  have hz := cancel_X ((XT_anti _).symm.left (X_T (across e e)).symm).symm (X_vacuum (src e))
  rw [factor x h hl (fun _ hi hj => (X_T hi).mul_right (X_T hj))
    (fun _ hm => T_anti (mem_A.mp hm).2) hc,fromA,arms_prod,
    gate_cross _ (T_anti rfl),hz,TT_K,neg_avg,X_vac]
  simp [src,spin,others]

theorem dressed_RR (x : Fin 5 → Angle) (h : Large P 2) (e : Link P) :
    avg (dressed x) (R (src e) * R (dst e)) = others x e.2 * (x e.2).s := by
  have hl : Leaves e (fromB e) := subset_union_right
  have hc : ∀ f, f ≠ e → f ∉ fromB e → Commute (R (src e) * R (dst e)) (K f) := by
    intro f hf hn
    have hn' : dst e ≠ dst f := fun ht => hn (mem_B.mpr ⟨hf,ht.symm⟩)
    exact ((R_R ..).mul_right (R_T (across e f))).mul_left
      ((R_R ..).mul_right (R_T hn'))
  have hz := cancel_X ((XR_anti _).symm.left (X_R (across e e)).symm).symm (X_vacuum (src e))
  rw [factor x h hl (fun _ hi hj => (X_R hi).mul_right (X_R hj))
    (fun _ hm => R_anti (mem_B.mp hm).2) hc,fromB,arms_prod,
    gate_cross _ (R_anti rfl),hz,RR_K,neg_avg,X_vac]
  simp [dst,spin,others]

def gain (x : Fin 5 → Angle) (d : Fin 5) :=
  ((others x d)^2 + 2 * others x d * (x d).s)/4

theorem dressed_swap (x : Fin 5 → Angle) (h : Large P 2) (e : Link P) :
    swapCost (dressed x) (src e) (dst e) = 1/2 - 2 * gain x e.2 := by
  have hs := swap_avg (dressed x) (across e e)
  rw [dressed_mass,dressed_XX x h e,dressed_TT x h e,dressed_RR x h e] at hs
  unfold gain
  linarith

end Bilayer.Order
