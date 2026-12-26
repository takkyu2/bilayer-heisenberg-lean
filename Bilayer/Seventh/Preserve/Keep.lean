module

public import Bilayer.Seventh.Preserve.Fresh
public import Bilayer.Stamp.Factory

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

open Stamp
variable {F G : ℕ → Rows} {Z' H' : Plan}

theorem Agree.up (h : Agree j A B) : Agree j (inject A) (inject B) :=
  h.map fun _ => le_rfl

theorem Agree.send (h : Agree j A B) (r : ℕ) : Agree j (sent r A) (sent r B) :=
  h.map fun _ => le_rfl

theorem agree_stencil (p r : ℕ) (v : List (ℕ × ℕ))
    (ha : Agree j A B) (hc : Agree j C D) (hz : Agree j Z Z') (hh : Agree j H H') :
    Agree j (stencil p r v A C Z H) (stencil p r v B D Z' H') := by
  unfold stencil
  have hy := (self j [seedItem]).append (ha.cost hc hz)
  have hk := (hh.append (self j (flipSign (reservePlan v)))).append (hc.mul hh).flip
  exact ((((ha.up.mul (self j (legPlan r))).append (ha.turn.up.mul (self j (legPlan p)))).append
    (hc.turn.up.mul (self j (legPlan r)))).append (hy.up.mul (hc.send r)).flip).append
    (hk.up.mul (self j (legPlan p)))

theorem agree_channel (p r : ℕ) (v : List (ℕ × ℕ))
    (hm : j ≤ m) (hn : j ≤ n) (h : ∀ k ≤ j, F k = G k)
    (ha : Agree j A B) (hc : Agree j C D) (hz : Agree j Z Z') :
    Agree j (channel p r v m F A C Z) (channel p r v n G B D Z') := by
  have hw := trace_agree hm hn h (rawLoss A C Z) (rawLoss B D Z')
  simp only [channel]
  split
  · exact agree_stencil p r v ha hc hz hw
  exact agree_stencil p r v hc ha hz hw

def Extend (j : ℕ) (L M : Records) := ∃ N : Records, L = M ++ N ∧ ∀ e ∈ N, j < e.deg

theorem Extend.low {L M : Records} (h : Extend j L M) (f : Record → Rows) :
    Agree j (takePlan f L) (takePlan f M) := by
  obtain ⟨N,rfl,he⟩ := h
  have hn : cap j (takePlan f N) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨e,hen,rfl⟩ := List.mem_map.mp ha
    simpa only [item,Nat.ble_eq,not_le] using he e hen
  unfold Agree cap takePlan at *
  rw [List.map_append,List.filter_append,hn,List.append_nil]

end Bilayer.Triplet.Cluster.Diagram.Preserve
