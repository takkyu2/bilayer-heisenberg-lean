module

public import Bilayer.Stamp.Stencil

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {p r : ℕ} {X Y Z H : Plan}

theorem stencil_eq (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hv : Visible c n r) (h : Ordered p r) (v : List (ℕ × ℕ))
    (hx : ∀ a ∈ X, usable c (table a.rows)) (hy : ∀ a ∈ Y, usable c (table a.rows))
    (Z H : Plan) :
    readAt (plot n) z t (stencil p r v X Y Z H) =
      symbol z (rate v t) (atPt n p) (atPt n r)
        (interpret n z t X) (interpret n z t Y) (interpret n z t Z) (interpret n z t H) := by
  simp only [stencil,readAt_append,readAt_sub,readAt_times,leg_read,read_up,read_sent hv hz t hy,
    correction,calc_join,calc_minus',calc_product',reserve_read,calc_turn hc hz t hx,
    calc_turn hc hz t hy,calc_cons',calc_empty,add_zero,eval_seed,symbol,along h,seed_along h,
    sub_eq_add_neg,add_assoc]
end Bilayer.Triplet.Cluster.Stamp
