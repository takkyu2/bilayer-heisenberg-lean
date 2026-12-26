module

public import Bilayer.Range.Run
public import Bilayer.Sweep.Trial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

variable {a : Atlas} {z : ℕ → ℕ} {H : Plate} {o : Cells P} {l : List Step}

open RP (Link)
variable {os ins : List Step} {d : Fin 5}

/-! # Evaluating the actual variational energy on the periodic box -/

def full (z : ℕ → ℕ) (P : Period) : Wave P :=
  sweep (knobs z) true univ (trial (envelope (long z P)))

theorem full_mass (z : ℕ → ℕ) (P : Period) : mass (full z P) = 1 := by
  rw [full,sweep_mass,trial_envelope]

theorem lift_run (h : Layout a d os ins) (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (o : Cells P) (z : ℕ → ℕ) (hf : ∀ s ∈ l, Fits a true s) :
    runList (knobs z) true (l.map (lift P o a true)) (trial (envelope (long z P))) =
      act z (h.chart hl o) l := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    obtain ⟨h₁,h₂⟩ := lift_pair h hl hd o (hf s (List.mem_cons_self ..))
    have ht : tag true (lift P o a true s).2 = s.key := (hf s (List.mem_cons_self ..)).2.2.2
    rw [List.map_cons,act]
    change pulse (knobs z) true (lift P o a true s) (runList (knobs z) true _ _) = _
    rw [ih (fun f he => hf f (List.mem_cons_of_mem _ he)),pulse,ht,
      show focus true _ = _ from h₂,show focus (!true) _ = _ from h₁]
    rfl

theorem avg_outer (h : Layout a d os ins) (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (o : Cells P) (z : ℕ → ℕ) (hA : Local (o,d) A) :
    avg (full z P) A = avg (act z (h.chart hl o) os) A := by
  obtain ⟨ho,_,h₁,_⟩ := h.2.2.2.2
  have hu := lift_covers h hl hd o ho h₁ (chart_left h hl o).symm (chart_right h hl o hd).symm
  have h₀ (f : Link P) (_ : f ∈ univ) (hf : f ∉ (os.map (lift P o a true)).toFinset) :
      Commute A (blade true f) ∧ Commute (1 : Op P) (blade true f) :=
    ⟨hA _ _ fun ht => hf (List.mem_toFinset.mpr (hu f ht)),Commute.one_left _⟩
  have h' := strip_rest (knobs z) true (subset_univ _) (trial (envelope (long z P))) 1 A h₀
  simp only [one_apply_eq_self] at h'
  rw [full,h',sweep_list _ _ (lift_nodup h hl hd o ho),lift_run h hl hd o z ho.1]

theorem energy_eq (h : Laid a c o) (b : Bool) (hs : (plate b).Sound a)
    (hw : Large P 16) (hz : z 8 = 0) (h₀ : (c 0).2 = false) (h₁ : (c 1).2 = true) :
    (priceInt z b:ℝ) * (-avg (act z c (outer b)) (X (c 0) * X (c 1))
      - avg (act z c (outer b)) (T (c 0) * T (c 1)) + avg (act z c (outer b)) (R (c 0) * R (c 1))) =
      (valueInt z b:ℝ) := by
  obtain ⟨hx,hy,hr⟩ := active_start b
  rw [valueInt,priceInt,Int.cast_sub,Int.cast_sub,Int.cast_mul,mul_add,mul_sub,mul_neg,
    run_eq h hs hw hz (walk_outer b) hx (masked_XX h₀ h₁),
    run_eq h hs hw hz (walk_outer b) hy (masked_TT c),
    run_eq h hs hw hz (walk_outer b) hr (masked_RR h₀ h₁)]
  ring

theorem on_link (hw : Large P 16) (hz : z 8 = 0)
    (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (r : Cells P) (d : Fin 5) :
    (priceInt z (isRung d) : ℝ) *
        (1 - 2 * swapCost (full z P) (src (r,d)) (dst (r,d))) =
      (valueInt z (isRung d) : ℝ) := by
  have h := atlas_layout d
  have h₁ := chart_left h hl r
  have h₂ := chart_right h hl r hd
  have h₀ : Laid (atlas d) (h.chart hl r) r := ⟨fun _ => rfl,h.1⟩
  have h₃ := energy_eq h₀ (isRung d) (sound d) hw hz (by rw [h₁]; rfl) (by rw [h₂]; rfl)
  rw [h₁,h₂] at h₃
  have hv := swap_avg (full z P) (Order.across (r,d) (r,d))
  rw [full_mass,avg_outer h hl hd r _ (local_X _),
    avg_outer h hl hd r _ (local_T _),avg_outer h hl hd r _ (local_R _)] at hv
  rw [hv,← h₃]
  ring

end Bilayer.Range
