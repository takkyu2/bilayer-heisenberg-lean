module

public import Bilayer.Stamp.Plot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

/-! # Moving an endpoint into the reserved slot -/

variable {p : ℕ}

def labelled (p k : ℕ) := if Nat.beq p k then 0 else k+1
def sent (p : ℕ) (V : Plan) : Plan := V.map (rename (labelled p))

def Visible (c : Chart) (n p : ℕ) : Prop :=
  ∀ k, safe c (pt k) → (wrap n (pt k) = wrap n (pt p) ↔ k = p)

theorem left_visible (hc : c.Fits n) : Visible c n origin := by
  intro k hk
  rw [pt_origin,map_zero,safe_zero hc hk,← pt_origin,pt_inj.eq_iff]

theorem right_visible (hc : c.Fits n) : Visible c n right := by
  intro k hk
  rw [pt_right,show wrap n east = ex n by rfl,safe_east hc hk,← pt_right,pt_inj.eq_iff]

theorem plot_labelled (hp : Visible c n p) {k : ℕ} (hk : safe c (pt k)) :
    plot n (pt (labelled p k)) =
      Equiv.swap (some (wrap n (pt p))) none (some (wrap n (pt k))) := by
  simp only [labelled,Nat.beq_eq]
  split
  next h => subst k; rw [Equiv.swap_apply_left,plot_zero]
  next h =>
    rw [Equiv.swap_apply_of_ne_of_ne _ (by simp),plot_succ]
    intro he
    exact h ((hp k hk).mp (Option.some.inj he)).symm

theorem transfer_net (hp : Visible c n p) (hz : 0 < z) {w : Pairs}
    (hw : ok c (Compact.decode w)) :
    net (plot n) z (change (labelled p) w) =
      transfer (wrap n (pt p)) (localVal n z w) := by
  induction w with
  | nil =>
    change (1:Poly (Option (Rung n))) = transfer (wrap n (pt p)) 1
    rw [transfer,lift_one,pull_one]
  | cons a w ih =>
    rw [Compact.decode,List.map_cons,← Compact.decode,ok_cons] at hw
    rw [change,List.map_cons,← change,net_cons,ih hw.2.2,val_cons,transfer,transfer,
      lift_mul,lift_cord,pull_mul,pull_cord hz]
    simp only [Prod.map_fst,Prod.map_snd] at hw ⊢
    rw [plot_labelled hp hw.1,plot_labelled hp hw.2.1]

theorem transfer_rows (hp : Visible c n p) (hz : 0 < z) (hT : usable c (table T)) :
    amountAt (plot n) z (relist (labelled p) T) = transfer (wrap n (pt p)) (value n z T) := by
  induction T with
  | nil => change (0:Poly (Option (Rung n))) = transfer (wrap n (pt p)) 0; simp [transfer]
  | cons e T ih =>
    rw [usable,table,List.map_cons,← table,List.all_cons,Bool.and_eq_true] at hT
    rw [relist,List.map_cons,← relist,amountAt_cons,value_cons,ih hT.2]
    have he : ok c (Compact.decode e.2) := hT.1
    simp only [transfer_net hp hz he,transfer,map_add,map_smul]
end Bilayer.Triplet.Cluster.Stamp
