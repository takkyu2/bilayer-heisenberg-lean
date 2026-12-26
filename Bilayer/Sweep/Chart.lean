module

public import Bilayer.Sweep.Evaluator
public import Bilayer.Sweep.Local

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Validity conditions on the two lists and embedding in the torus -/

open Pauli.Patch (Inside disp q_inj)

abbrev Atlas := Pin → Cell × Bool

def Step.left (s : Step) (p : Bool) := if p then s.j else s.i
def Step.right (s : Step) (p : Bool) := if p then s.i else s.j

def direction (v : Cell) : Fin 5 :=
  if v.1 = 1 then 1 else if v.1 = -1 then 3 else
  if v.2 = 1 then 2 else if v.2 = -1 then 4 else 0

def dir (a : Atlas) (p : Bool) (s : Step) :=
  direction ((a (s.left p)).1 - (a (s.right p)).1)

def Fits (a : Atlas) (p : Bool) (s : Step) : Prop :=
  (a (s.left p)).2 = false ∧ (a (s.right p)).2 = true ∧
  (a (s.left p)).1 - (a (s.right p)).1 = disp (dir a p s) ∧
  tag p (dir a p s) = s.key

def Sound (a : Atlas) (p : Bool) (l : List Step) : Prop :=
  (∀ s ∈ l, Fits a p s) ∧ (l.map fun s => (s.left p,s.right p)).Nodup

def Spans (a : Atlas) (p : Bool) (l : List Step) (i j : Pin) : Prop :=
  ∀ d : Fin 5, (∃ s ∈ l, s.left p = i ∧ dir a p s = d) ∧
    (∃ s ∈ l, s.right p = j ∧ dir a p s = d)

def Layout (a : Atlas) (d : Fin 5) (os ins : List Step) : Prop :=
  (∀ i, Inside 3 (a i).1) ∧ (∀ i j, a i = a j → i = j) ∧
  a 0 = (0,false) ∧ a 1 = (-disp d,true) ∧
  Sound a true os ∧ Sound a false ins ∧ Spans a true os 0 1 ∧
  ∀ s ∈ os, Spans a false ins (s.left true) (s.right true)

instance (a : Atlas) (d : Fin 5) (os ins : List Step) : Decidable (Layout a d os ins) := by
  unfold Layout Inside Sound Fits Spans; infer_instance

variable {a : Atlas} {d : Fin 5} {os ins : List Step}

def Layout.chart (h : Layout a d os ins) (hl : Large P 6) (r : Cells P) : Chart P where
  toFun i := (r + q P (a i).1,(a i).2)
  inj' i j he := by
    simp only [Prod.mk.injEq,add_right_inj] at he
    exact h.2.1 _ _ (Prod.ext (q_inj hl (h.1 i) (h.1 j) he.1) he.2)

theorem chart_apply (h : Layout a d os ins) (hl : Large P 6) (r : Cells P) (i : Pin) :
    h.chart hl r i = (r + q P (a i).1,(a i).2) := rfl

theorem chart_left (h : Layout a d os ins) (hl : Large P 6) (r : Cells P) :
    h.chart hl r 0 = src (r,d) := by
  simp [chart_apply,h.2.2.1,src]

theorem chart_right (h : Layout a d os ins) (hl : Large P 6) (r : Cells P)
    (hd : step P = disp) :
    h.chart hl r 1 = dst (r,d) := by
  simp [chart_apply,h.2.2.2.1,dst,hd,sub_eq_add_neg]

def lift (P : Period) (r : Cells P) (a : Atlas) (p : Bool) (s : Step) : Link P :=
  (r + q P (a (s.left p)).1,dir a p s)

variable {p : Bool} {s : Step}

theorem lift_pair (h : Layout a d os ins) (hl : Large P 6) (hd : step P = disp)
    (r : Cells P) (hs : Fits a p s) :
    src (lift P r a p s) = h.chart hl r (s.left p) ∧
    dst (lift P r a p s) = h.chart hl r (s.right p) := by
  obtain ⟨ha,hb,hv,_⟩ := hs
  simp [src,dst,lift,chart_apply,ha,hb,hd,← hv,sub_eq_add_neg,
    add_assoc,add_comm,add_left_comm]


variable (h : Layout a d os ins) (hl : Large P 6) (hd : step P = disp) (r : Cells P)
  {l : List Step}

include h hl hd

theorem lift_nodup (hs : Sound a p l) : (l.map (lift P r a p)).Nodup := by
  obtain ⟨hf,hn⟩ := hs
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at hn ⊢
  refine hn.imp_of_mem ?_
  intro u v hu hv hne he
  obtain ⟨hu₁,hu₂⟩ := lift_pair h hl hd r (hf u hu)
  obtain ⟨hv₁,hv₂⟩ := lift_pair h hl hd r (hf v hv)
  rw [he] at hu₁ hu₂
  apply hne
  exact Prod.ext ((h.chart hl r).injective (hu₁.symm.trans hv₁))
    ((h.chart hl r).injective (hu₂.symm.trans hv₂))

theorem lift_covers (hs : Sound a p l) {i j : Pin} (hh : Spans a p l i j)
    {e : Link P} (hi : src e = h.chart hl r i) (hj : dst e = h.chart hl r j) :
    Covers e (l.map (lift P r a p)) := by
  intro f hf
  rcases hf with he|he
  · obtain ⟨s,hm,hi',hd'⟩ := (hh f.2).1
    obtain ⟨he',_⟩ := lift_pair h hl hd r (hs.1 _ hm)
    rw [hi',← hi,he] at he'
    exact List.mem_map.mpr ⟨s,hm,Prod.ext (congrArg (fun i : Site P => i.1) he') hd'⟩
  obtain ⟨s,hm,hj',hd'⟩ := (hh f.2).2
  obtain ⟨_,he'⟩ := lift_pair h hl hd r (hs.1 _ hm)
  rw [hj',← hj,he] at he'
  have heq : (lift P r a p s).2 = f.2 := hd'
  simp only [dst,heq,Prod.mk.injEq,sub_left_inj] at he'
  exact List.mem_map.mpr ⟨s,hm,Prod.ext he'.1 heq⟩

theorem lift_act (w : ℕ → Angle) (hf : ∀ s ∈ l, Fits a p s) (k : List Step) :
    runList w p (l.map (lift P r a p)) (execute w (h.chart hl r) k) =
      execute w (h.chart hl r) (l ++ k) := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    obtain ⟨h₁,h₂⟩ := lift_pair h hl hd r (hf s (List.mem_cons_self ..))
    have ht : tag p (lift P r a p s).2 = s.key := (hf s (List.mem_cons_self ..)).2.2.2
    rw [List.map_cons, List.cons_append,execute]
    change pulse w p (lift P r a p s) (runList w p _ _) = _
    rw [ih (fun f he => hf f (List.mem_cons_of_mem _ he)),pulse,ht]
    cases p
    · rw [show focus false _ = _ from h₁,show focus (!false) _ = _ from h₂]; rfl
    · rw [show focus true _ = _ from h₂,show focus (!true) _ = _ from h₁]; rfl


theorem avg_of_layout (w : ℕ → Angle) {A : Op P} (hA : Local (r,d) A) :
    avg (two w P) A = avg (execute w (h.chart hl r) (os ++ ins)) A := by
  obtain ⟨ho,hi,h₁,h₂⟩ := h.2.2.2.2
  have hu := lift_covers h hl hd r ho h₁ (chart_left h hl r).symm (chart_right h hl r hd).symm
  have hv : ∀ e ∈ os.map (lift P r a true), Covers e (ins.map (lift P r a false)) := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
    have hb := lift_pair h hl hd r (ho.1 s hs)
    exact lift_covers h hl hd r hi (h₂ s hs) hb.1 hb.2
  have hh := lift_act h hl hd r w hi.1 []
  rw [List.append_nil,execute] at hh
  rw [cut w hA (lift_nodup h hl hd r ho) (lift_nodup h hl hd r hi) hu hv,
    hh,lift_act h hl hd r w ho.1]

end Bilayer.Sweep
