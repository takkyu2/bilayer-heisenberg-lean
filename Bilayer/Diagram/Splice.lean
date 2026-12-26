module

public import Bilayer.Diagram.Pluck

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Integer evaluation of the trace on a matching -/

def splice (w : Net) : ℕ × Net :=
  if (ends w).Nodup then
    match pluck 0 w with
    | none => (0,[])
    | some (a,v) =>
      if a = east then (3,v) else
      match pluck east v with
      | none => (0,[])
      | some (b,s) => (1,(a,b)::s)
  else (0,[])

variable {n : ℕ} {z : ℝ} {a b : Cell} {w v : Net} {c : Chart}

theorem ok_of_perm (hw : ok c w) (hp : (ends w).Perm (a::b::ends v)) :
    safe c a ∧ safe c b ∧ ok c v := by
  have he : ∀ x ∈ a::b::ends v, safe c x :=
    fun x hx => ok_iff.mp hw x (hp.mem_iff.mpr hx)
  rwa [List.forall_mem_cons,List.forall_mem_cons,← ok_iff] at he

theorem splice_exact (hc : c.Fits n) (hz : 0 < z) (hw : ok c w)
    (h₀ : 0 ∈ ends w) (h₁ : east ∈ ends w) :
    trace z 0 (ex n) (localNet n z w) =
      (↑(splice w).1:ℂ) • localNet n z (splice w).2 := by
  by_cases hn : (ends w).Nodup
  · cases he : pluck 0 w with
    | none => exact (pluck_none he h₀).elim
    | some q =>
      rcases q with ⟨a,v⟩
      obtain ⟨hp,hm⟩ := pluck_some he
      have h' := hp.nodup hn
      rw [List.nodup_cons,List.mem_cons,List.nodup_cons] at h'
      have hv := (ok_of_perm hw hp).2.2
      have h₀' : (0:Cell) ∉ ends v := fun e => h'.1 (Or.inr e)
      rw [hm n z,map_zero,splice,ite_eq_left hn,he]
      by_cases h : a = east
      · subst a
        rw [show wrap n east = ex n from rfl,trace_loop hz (east_ne n)
          (local_left hc hv h₀' z) (local_right hc hv h'.2.1 z)]
        norm_num
      have h₁' : east ∈ ends v := by
        have := hp.mem_iff.mp h₁
        simpa [show east ≠ 0 by decide,Ne.symm h] using this
      cases hq : pluck east v with
      | none => exact (pluck_none hq h₁').elim
      | some q =>
        rcases q with ⟨b,s⟩
        obtain ⟨hp',hm'⟩ := pluck_some hq
        obtain ⟨_,hb,hs⟩ := ok_of_perm hv hp'
        have ha := (ok_of_perm hw hp).2.1
        have h₂ := hp'.nodup h'.2.2
        rw [List.nodup_cons,List.mem_cons] at h₂
        have h₀'' : (0:Cell) ∉ ends s := fun e =>
          h₀' (hp'.mem_iff.mpr (by simp [e]))
        have ha₀ : (0:Cell) ≠ a := fun e => h'.1 (Or.inl e)
        have hb₀ : (0:Cell) ≠ b := fun e => h₀' (hp'.mem_iff.mpr (by simp [e]))
        rw [hm' n z,← mul_assoc]
        simp only [ite_eq_right h,hq,Nat.cast_one,one_smul]
        exact trace_join hz (east_ne n)
          (Ne.symm ((safe_zero hc ha).not.mpr ha₀.symm)) (Ne.symm ((safe_east hc ha).not.mpr h))
          (Ne.symm ((safe_zero hc hb).not.mpr hb₀.symm))
          (Ne.symm ((safe_east hc hb).not.mpr fun e => h₂.1 (Or.inl e.symm)))
          (local_left hc hs h₀'' z) (local_right hc hs (fun e => h₂.1 (Or.inr e)) z)
  simp [splice,hn,localNet,weave_zero z (wrap n) hn]

end Bilayer.Triplet.Cluster.Diagram
