module

public import Bilayer.Order.Circuit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Neighbourhoods without parallel links -/

theorem simple_box (hn : 0 < n) : Large (box n g) 2 :=
  box_large g (by unfold side; omega)

theorem dir_inj (h : Large P 2) : Function.Injective (fun d => q P (step P d)) := by
  have hs : ∀ d, Pauli.Patch.Inside 1 (step P d) := by
    unfold step Pauli.Patch.Inside
    cases P.mono <;> decide +kernel
  have hi : Function.Injective (step P) := by
    unfold Function.Injective step
    cases P.mono <;> decide +kernel
  intro d f hdf
  exact hi (Pauli.Patch.q_inj (n:=1) h (hs _) (hs _) hdf)

theorem link_eq (h : Large P 2) {e f : Link P} (hl : src e = src f)
    (hr : dst e = dst f) : e = f := by
  have he : e.1 = f.1 := congrArg (fun i : Site P => i.1) hl
  simp only [dst,Prod.mk.injEq,he,sub_right_inj,and_true] at hr
  exact Prod.ext he (dir_inj h hr)

/-- Direction labels are always taken as seen by the A endpoint. -/
def incident (i : Site P) (d : Fin 5) : Link P :=
  (if i.2 then i.1 + q P (step P d) else i.1,d)

def nbr (i : Site P) (d : Fin 5) : Site P :=
  if i.2 then src (incident i d) else dst (incident i d)

theorem nbr_ne (i : Site P) (d : Fin 5) : i ≠ nbr i d := by
  rcases i with ⟨r,_|_⟩ <;> simp [nbr,src,dst]

theorem nbr_inj (h : Large P 2) (i : Site P) : Function.Injective (nbr i) := by
  rcases i with ⟨r,_|_⟩ <;> intro d e hd <;>
    simp [nbr,src,dst,incident] at hd <;> exact dir_inj h hd

def arms (i : Site P) (p : Fin 5) : Finset (Link P) :=
  (univ.erase p).image (incident i)

theorem arms_prod (x : Fin 5 → Angle) (i : Site P) (p : Fin 5) :
    (∏ f ∈ arms i p, (x f.2).c) = ∏ d ∈ univ.erase p, (x d).c := by
  have hi : Function.Injective (incident i) := fun _ _ h => congrArg Prod.snd h
  rw [arms, prod_image hi.injOn]
  rfl

def fromA (e : Link P) := arms (src e) e.2
def fromB (e : Link P) := arms (dst e) e.2

theorem mem_A {e f : Link P} : f ∈ fromA e ↔ f ≠ e ∧ src f = src e := by
  simp only [fromA,arms,mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨fun h => hd (congrArg Prod.snd h),rfl⟩
  rintro ⟨hf,h⟩
  have h₁ : f.1 = e.1 := congrArg (fun i : Site P => i.1) h
  exact ⟨f.2,fun h₂ => hf (Prod.ext h₁ h₂),Prod.ext h₁.symm rfl⟩

theorem mem_B {e f : Link P} : f ∈ fromB e ↔ f ≠ e ∧ dst f = dst e := by
  simp only [fromB,arms,mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨fun h => hd (congrArg Prod.snd h),by simp [dst,incident]⟩
  rintro ⟨hf,h⟩
  simp only [dst,Prod.mk.injEq,and_true] at h
  refine ⟨f.2, fun h₂ => hf (Prod.ext ?_ h₂), Prod.ext ?_ rfl⟩
  · rw [h₂] at h; exact sub_left_inj.mp h
  · simp [incident,dst,← h]

theorem AB_disjoint (h : Large P 2) (e : Link P) : Disjoint (fromA e) (fromB e) := by
  refine disjoint_left.mpr fun f hf h' => ?_
  rw [mem_A] at hf
  exact hf.1 (link_eq h hf.2 (mem_B.mp h').2)

theorem X_src (f : Link P) : Anti (X (src f)) (K f) :=
  ((XR_anti _).symm.left (X_T (across f f)).symm).symm

theorem X_dst (f : Link P) : Anti (X (dst f)) (K f) :=
  ((XT_anti _).symm.right (X_R (across f f).symm).symm).symm

theorem miss {i : Site P} {f : Link P} (h : i ≠ src f) (h' : i ≠ dst f) :
    Commute (X i) (K f) := (X_R h).mul_right (X_T h')

theorem miss_A {e f : Link P} (h : src e ≠ src f) :
    Commute (X (src e)) (K f) := miss h (across e f)
theorem miss_B {e f : Link P} (h : dst e ≠ dst f) :
    Commute (X (dst e)) (K f) := miss (across f e).symm h

def Leaves (e : Link P) (s : Finset (Link P)) := s ⊆ fromA e ∪ fromB e

theorem leaf (h : Large P 2) {e : Link P} {s : Finset (Link P)} (hl : Leaves e s)
    {f : Link P} (hf : f ∈ s) : ∃ i, i ≠ src e ∧ i ≠ dst e ∧ Anti (X i) (K f) ∧
    ∀ r ∈ insert e s, r ≠ f → Commute (X i) (K r) := by
  have hside : ∀ r ∈ insert e s, src r = src e ∨ dst r = dst e := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact .inl rfl
    exact (mem_union.mp (hl hr)).imp (fun h => (mem_A.mp h).2) (fun h => (mem_B.mp h).2)
  rcases mem_union.mp (hl hf) with hf|hf
  · obtain ⟨hne,he⟩ := mem_A.mp hf
    have hd : dst f ≠ dst e := fun ht => hne (link_eq h he ht)
    refine ⟨dst f,(across e f).symm,hd,X_dst _,fun r hr hr' => miss_B (fun ht => ?_)⟩
    rcases hside _ hr with hs|hs
    · exact hr' (link_eq h (hs.trans he.symm) ht.symm)
    · exact hd (ht.trans hs)
  obtain ⟨hne,he⟩ := mem_B.mp hf
  have hd : src f ≠ src e := fun ht => hne (link_eq h ht he)
  refine ⟨src f,hd,across f e,X_src _,fun r hr hr' => miss_A (fun ht => ?_)⟩
  rcases hside _ hr with hs|hs
  · exact hd (ht.trans hs)
  · exact hr' (link_eq h ht.symm (hs.trans he.symm))

end Bilayer.Order
