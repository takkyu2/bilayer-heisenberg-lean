module

public import Bilayer.Blend.Fold

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Blend
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

def layers (V : Plan) (j : ℕ) : Rows := layerRows j V

def Priced (s : Units) (m : ℕ) (V : Plan) (f : ℕ) : Prop :=
  (later m V).isEmpty ∧ Charged s (layers V) m f

theorem priced_bound (h : Domain s z t) (ht : 0 < s.limit)
    {f : ℕ} (hp : Priced s m V f) :
    total (interpret n z t V) ≤ cash f := by
  have hl : later m V = [] := by simpa using hp.1
  rw [← flatten_calc m,flattenPlan,rebuild,hl,List.append_nil,early_eq]
  exact combined_bound h ht hp.2

theorem profile (h : Ready c L) (hs : limited c) (hc : c.Fits n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) {A B : ℝ}
    (ha : total (interpret n z t (xs L)) ≤ A) (hb : total (interpret n z t (ws L)) ≤ B) :
    Control z (rate v t) A B (centre n z t (Compact.expand (raw (complete c v L)))) := by
  rw [raw_complete,expand_input]
  obtain ⟨h₀,_,h₁⟩ := h.actual hs hc hr.pos t
  rw [h₀] at ha
  rw [h₁] at hb
  have hp := centre_profile hr.pos n (Compact.expand (raw L)) t
  refine ⟨centre_iso hr.pos t n _,?_⟩
  intro i j hj
  rw [extra n hr.pos]
  refine ⟨?_,(hp.2.2 i j hj).le.trans hb⟩
  have h₂ := hp.2.1 i
  rw [total_split j,total_split (ex n) (hit 0 _),hp.2.2 i j hj] at h₂
  exact (add_right_cancel h₂).le.trans ha

theorem tail {e : Record} (hr : Domain s z t) {A : ℝ}
    (ha : cash (sumPlan s (xs [e])) + total (interpret n z t (xs L)) ≤ A) :
    total (interpret n z t (xs (e :: L))) ≤ A := by
  rw [show xs (e :: L) = xs [e] ++ xs L from rfl,calc_join]
  exact (total_add _ _).trans ((add_le_add
    (sides_paid hr n Record.x [e]).sum_bound le_rfl).trans ha)

end Bilayer.Triplet.Cluster.Diagram.Blend
