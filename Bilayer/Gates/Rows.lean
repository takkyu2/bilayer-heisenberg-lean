module

public import Bilayer.Gates.Merge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

def batch (n : ℕ) (z t : ℝ) (d : ℕ) (U : Rows) :=
  (t:ℂ)^d • value n z U

theorem at_wrap (n : ℕ) (z : ℝ) (T : Rows) :
    value n z T = amountAt (wrap n) z T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [value_cons,amountAt_cons,ih]
    rfl

def watch (L : List ℕ) (T : Rows) := L.filter fun k => (Packets.footprint T).contains k
/-- No square root is needed for a single row. In particular an
integer coefficient of 12 at first order stays 12. -/
def basicFee (s : Units) (d : ℕ) (T : Rows) :=
  if T.length ≤ 1 then Weighted.amount s d T else Loops.fee s d T

def billAt (s : Units) (d : ℕ) (L : List ℕ) (T : Rows) : Ticket :=
  (watch L T, basicFee s d T)

theorem covered_rows (hr : Domain s z t) (h : Loops.valid T) (L : List ℕ) (d : ℕ) :
    Covered (wrap n) (billAt s d L T) (batch n z t d T) := by
  constructor
  · intro k hk
    have h' : k ∈ Packets.footprint T := List.contains_iff_mem.mp (List.mem_filter.mp hk).2
    cases T with
    | nil => simp [Packets.footprint] at h'
    | cons e V =>
      have ha : Loops.common e.2 (e::V) := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|h₁
        · exact List.Perm.refl _
        exact (show Loops.common _ _ from h) _ h₁
      have hm := (Loops.one_support (wrap n ∘ pt) ha).filled
        (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=wrap n ∘ pt) h'))
      rw [Filled,batch,at_wrap,Loops.net_common _ z ha,map_smul,map_smul]
      rw [Filled] at hm
      exact congrArg _ (congrArg _ hm)
  rw [batch,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.nonneg]
  simp only [billAt,basicFee]
  split
  · exact Weighted.amount_le hr d T
  exact Loops.fee_le hr d h

variable {P : BellVec n → Prop}

theorem pay_flat (hr : Domain s z t) (L : List ℕ) (d : ℕ) (K : List Rows)
    (hv : ∀ T ∈ K, Loops.valid T) (hp : ∀ T ∈ K, P (batch n z t d T)) :
    Rates (wrap n) P (K.map (billAt s d L)) (batch n z t d K.flatten) := by
  induction K with
  | nil => simp [batch,value,table]; exact .nil
  | cons a l ih =>
    simp only [List.forall_mem_cons] at hv hp
    rw [List.map_cons,List.flatten_cons,batch,value_append,smul_add]
    exact .cons (covered_rows hr hv.1 L d) hp.1 (ih hv.2 hp.2)

def invoice (s : Units) (d : ℕ) (L : List ℕ) (T : Rows) :=
  collect ((Loops.groups (Loops.sortedRows T)).map (billAt s d L))

theorem pay_rows (hr : Domain s z t) (L : List ℕ) (d : ℕ) (hp : ClosedUnder P)
    (hs : ∀ U ⊆ T, P (batch n z t d U)) :
    Rates (wrap n) P (invoice s d L T) (batch n z t d T) := by
  have h := pay_flat hr L d (Loops.groups (Loops.sortedRows T)) (P:=P)
    (Loops.groups_valid _) (fun U hu => hs U (fun e he => by
      rw [← (Loops.sortedRows_perm T).mem_iff,← Loops.groups_flat (Loops.sortedRows T)]
      exact List.mem_flatten.mpr ⟨U,hu,he⟩))
  rw [Loops.groups_flat,batch,value_perm (Loops.sortedRows_perm T)] at h
  exact h.collect hp

theorem skip_invoice {i j : Rung n} (s : Units) (d : ℕ) (T : Rows) {L : List ℕ}
    (hi : ∀ k ∈ L, wrap n (pt k) ≠ i ∧ wrap n (pt k) ≠ j) :
    skip (wrap n) i j (invoice s d L T) := by
  intro a ha k hk
  obtain ⟨b,hb,h⟩ := collect_sub ha
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hb
  rw [h] at hk
  exact hi k (List.mem_filter.mp hk).1

end Bilayer.Triplet.Cluster.Diagram.Gates
