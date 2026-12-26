module

public import Bilayer.Sweep.Rotation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # The two successive sweeps and their exact range of dependence -/

def focus (p : Bool) (e : Link P) := if p then dst e else src e
def tag (p : Bool) (d : Fin 5) : ℕ := (if p then 2 else 0) + if d = 0 then 1 else 0

theorem opposite (p : Bool) (e f : Link P) : focus p e ≠ focus (!p) f := by
  cases p
  · exact across e f
  · exact (across f e).symm

def blade (p : Bool) (e : Link P) := edge (focus p e) (focus (!p) e)

variable (w : ℕ → Angle) (p : Bool)
def pulse (e : Link P) := rot (w (tag p e.2)) (focus p e) (focus (!p) e)

theorem pulse_comm {e : Link P} {A : Op P} (h : Commute A (blade p e)) :
    Commute A (pulse w p e) := rot_comm _ h

theorem pulse_pulse (e f : Link P) : Commute (pulse w p e) (pulse w p f) :=
  pulse_comm w p (pulse_comm w p (edge_comm (opposite p f e) (opposite p e f))).symm

def sweep (s : Finset (Link P)) : Op P :=
  s.noncommProd (pulse w p) (fun _ _ _ _ _ => pulse_pulse w p ..)

@[simp] theorem sweep_nil : sweep w p (∅ : Finset (Link P)) = 1 :=
  noncommProd_empty ..

theorem sweep_cons {e : Link P} {s : Finset (Link P)} (h : e ∉ s) :
    sweep w p (insert e s) = pulse w p e * sweep w p s :=
  noncommProd_insert_of_notMem s e _ (fun _ _ _ _ _ => pulse_pulse w p ..) h

theorem sweep_mass (s : Finset (Link P)) (v : Wave P) :
    mass (sweep w p s v) = mass v := by
  induction s using Finset.induction_on with
  | empty => rw [sweep_nil,one_apply_eq_self]
  | @insert e s h ih =>
    rw [sweep_cons w p h,mul_apply_eq_comp,pulse,rot_mass _ (opposite p e e),ih]

theorem sweep_comm (s : Finset (Link P)) {A : Op P} (h : ∀ e ∈ s, Commute A (blade p e)) :
    Commute A (sweep w p s) := by
  induction s using Finset.induction_on with
  | empty => rw [sweep_nil]; exact Commute.one_right _
  | @insert e s he ih =>
    rw [sweep_cons w p he]
    exact (pulse_comm _ _ (h e (mem_insert_self ..))).mul_right
      (ih fun _ hf => h _ (mem_insert_of_mem hf))

def runList (s : List (Link P)) (v : Wave P) := s.foldr (fun e y => pulse w p e y) v

theorem sweep_list {s : List (Link P)} (hs : s.Nodup) (v : Wave P) :
    sweep w p s.toFinset v = runList w p s v := by
  induction s with
  | nil => rw [List.toFinset_nil,sweep_nil]; rfl
  | cons e s ih =>
    have ht := List.nodup_cons.mp hs
    rw [List.toFinset_cons,sweep_cons w p (by simpa using ht.1),mul_apply_eq_comp,ih ht.2]
    rfl

theorem strip_rest {s t : Finset (Link P)} (hs : s ⊆ t) (v : Wave P) (B A : Op P)
    (h : ∀ f ∈ t, f ∉ s → Commute A (blade p f) ∧ Commute B (blade p f)) :
    avg (B (sweep w p t v)) A = avg (B (sweep w p s v)) A := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases h' : t ⊆ s
    · rw [Subset.antisymm h' hs]
    obtain ⟨e,he,hen⟩ := Finset.not_subset.mp h'
    obtain ⟨ha,hb⟩ := h e he hen
    have hr := sweep_cons w p (notMem_erase e t)
    rw [insert_erase he] at hr
    rw [hr,mul_apply_eq_comp,← mul_apply_eq_comp,(pulse_comm _ _ hb).eq,
      mul_apply_eq_comp,pulse,rot_free _ (opposite p e e) ha]
    exact ih _ (erase_ssubset he) (subset_erase.mpr ⟨hs,hen⟩)
      (fun f hf => h _ (mem_of_mem_erase hf))

def touches (e f : Link P) := src e = src f ∨ dst e = dst f
def Covers (e : Link P) (s : List (Link P)) := ∀ f, touches e f → f ∈ s

theorem Covers.self {e : Link P} {s : List (Link P)} (h : Covers e s) : e ∈ s :=
  h e (.inl rfl)

def Local (e : Link P) (A : Op P) := ∀ (q : Bool) (f : Link P), ¬touches e f → Commute A (blade q f)

theorem body_comm {e f : Link P} (h : ¬touches e f) :
    Commute (blade false f) (blade true e) :=
  edge_comm (Ne.symm (fun hm => h (.inl hm))) (fun hm => h (.inr hm))

def two (P : Period) := sweep w true univ (sweep w false univ (vacuum P))

theorem two_mass (P : Period) : mass (two w P) = 1 := by
  rw [two,sweep_mass,sweep_mass,vacuum_mass]

theorem cut {e : Link P} {A : Op P} (h : Local e A) {os is : List (Link P)}
    (ho : os.Nodup) (hi : is.Nodup) (hc : Covers e os) (hs : ∀ f ∈ os, Covers f is) :
    avg (two w P) A = avg (runList w true os (runList w false is (vacuum P))) A := by
  have h₀ (f : Link P) (_ : f ∈ univ) (hf : f ∉ os.toFinset) :
      Commute A (blade true f) ∧ Commute (1 : Op P) (blade true f) :=
    ⟨h _ _ fun ht => hf (List.mem_toFinset.mpr (hc f ht)),Commute.one_left _⟩
  have h₁ (f : Link P) (_ : f ∈ univ) (hf : f ∉ is.toFinset) :
      Commute A (blade false f) ∧ Commute (sweep w true os.toFinset) (blade false f) := by
    have hx (r : Link P) (hr : r ∈ os) : ¬ touches r f :=
      fun ht => hf (List.mem_toFinset.mpr (hs r hr f ht))
    refine ⟨h _ _ (hx e hc.self), (sweep_comm _ _ _ ?_).symm⟩
    exact fun r hr => body_comm (hx r (List.mem_toFinset.mp hr))
  have h' := strip_rest w true (subset_univ _) (sweep w false univ (vacuum P)) 1 A h₀
  simp only [one_apply_eq_self] at h'
  rw [two,h',strip_rest w false (subset_univ _) _ _ _ h₁,
    sweep_list _ _ ho,sweep_list _ _ hi]


theorem local_pair {e : Link P} {A B : Op P}
    (ha : ∀ z, src e ≠ z → Commute A (R z) ∧ Commute A (T z))
    (hb : ∀ z, dst e ≠ z → Commute B (R z) ∧ Commute B (T z)) :
    Local e (A * B) := by
  intro q f hf
  have h1 : src e ≠ src f := fun h => hf (.inl h)
  have h2 : dst e ≠ dst f := fun h => hf (.inr h)
  have h3 := across e f
  have h4 := (across f e).symm
  have hc (z : Site P) (h : src e ≠ z) (h' : dst e ≠ z) :
      Commute (A*B) (R z) ∧ Commute (A*B) (T z) :=
    ⟨(ha z h).1.mul_left (hb z h').1,(ha z h).2.mul_left (hb z h').2⟩
  cases q
  · exact ((hc _ h1 h4).1.mul_right (hc _ h3 h2).2).smul_right _
  · exact ((hc _ h3 h2).1.mul_right (hc _ h1 h4).2).smul_right _

theorem local_X (e : Link P) : Local e (X (src e) * X (dst e)) :=
  local_pair (fun _ h => ⟨X_R h,X_T h⟩) (fun _ h => ⟨X_R h,X_T h⟩)

theorem local_T (e : Link P) : Local e (T (src e) * T (dst e)) :=
  local_pair (fun _ h => ⟨(R_T h.symm).symm,T_T ..⟩)
    (fun _ h => ⟨(R_T h.symm).symm,T_T ..⟩)

theorem local_R (e : Link P) : Local e (R (src e) * R (dst e)) :=
  local_pair (fun _ h => ⟨R_R ..,R_T h⟩) (fun _ h => ⟨R_R ..,R_T h⟩)

end Bilayer.Sweep
