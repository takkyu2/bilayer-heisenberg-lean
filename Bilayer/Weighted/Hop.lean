module

public import Bilayer.Weighted.Pairing

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Two terms with the same occupied endpoint

Expanding the square by unordered pairs of layers lets us apply
`joint_hop` to each off-diagonal pair before taking a norm.
-/

def around (a b : Item) : Item :=
  fuse (timesItem a (rot b)) (timesItem b (rot a))
    fun s => 817 * (timesItem a b).price s / 500 + 1

def along (a : Item) : Item := ⟨a.deg+a.deg,(timesItem a (rot a)).rows,
  fun s => 817 * (timesItem a a).price s / 1000 + 1⟩

def hops : Plan → Plan
  | [] => []
  | a::V => along a :: (V.map (around a) ++ hops V)

theorem eval_around (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (ha : usable c (table a.rows)) (hb : usable c (table b.rows)) :
    (around a b).eval n z t =
      a.eval n z t * shift 0 (ex n) (b.eval n z t) + b.eval n z t * shift 0 (ex n) (a.eval n z t) := by
  rw [around,eval_fuse _ _ _ _ (Nat.add_comm a.deg b.deg),eval_product,eval_product,
    eval_rot hc hz t ha,eval_rot hc hz t hb]

theorem eval_along (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (ha : usable c (table a.rows)) :
    (along a).eval n z t = a.eval n z t * shift 0 (ex n) (a.eval n z t) := by
  change (timesItem a (rot a)).eval n z t = _
  rw [eval_product,eval_rot hc hz t ha]

theorem calc_hops (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (h : ∀ a ∈ V, usable c (table a.rows)) :
    interpret n z t (hops V) = interpret n z t V * shift 0 (ex n) (interpret n z t V) := by
  induction V with
  | nil => simp [hops]
  | cons a V ih =>
    simp only [List.forall_mem_cons] at h
    have aux : interpret n z t (V.map (around a)) =
        a.eval n z t * shift 0 (ex n) (interpret n z t V) +
        interpret n z t V * shift 0 (ex n) (a.eval n z t) := by
      clear ih
      induction V with
      | nil => simp
      | cons b V ih =>
        simp only [List.forall_mem_cons] at h
        rw [List.map_cons,calc_cons',calc_cons',map_add,eval_around hc hz t h.1 h.2.1,ih ⟨h.1,h.2.2⟩]
        ring
    rw [hops,calc_cons',calc_join,aux,ih h.2,calc_cons',map_add,eval_along hc hz t h.1]
    ring

variable {p r : Cell}

def Direction (p r : Cell) := (p = 0 ∧ r = east) ∨ (p = east ∧ r = 0)

theorem two_hop (hz : 0 < z) {i j : Rung n} (h : i ≠ j)
    (hu : Filled i u ∧ Clear j u ∧ Isotropic u)
    (hv : Filled i v ∧ Clear j v ∧ Isotropic v) :
    total (u * shift i j v + v * shift i j u) ≤ 817/500 * (total u * total v) := by
  have he := joint_hop hz h hu.1 hu.2.1 hv.1 hv.2.1 hu.2.2
  rw [pair_move hz h hu.1 hu.2.1,pair_move hz h hv.1 hv.2.1,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,← smul_add,total_smul,
    norm_div,norm_neg,norm_one,Complex.norm_ofNat] at he
  rw [mul_comm v]
  unfold shift
  linarith only [he]

theorem hop_price (hc : c.Fits n) (hz : 0 < z) (hd : Direction p r)
    (ha : a.Side c p r) (hb : b.Side c p r) (hu : a.Paid s n z t) (hv : b.Paid s n z t) :
    total (a.eval n z t * shift 0 (ex n) (b.eval n z t) +
      b.eval n z t * shift 0 (ex n) (a.eval n z t)) ≤ 817/500 * cash ((timesItem a b).price s) := by
  have hw : r = 0 ∨ r = east := hd.elim (fun e => .inr e.2) (fun e => .inl e.2)
  have ha' := ha.one hc hz t hw
  have hb' := hb.one hc hz t hw
  have hx : total (a.eval n z t) * total (b.eval n z t) ≤ cash ((timesItem a b).price s) :=
    (mul_le_mul hu hv (total_nonneg _) (cash_nonneg _)).trans (cash_product ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by norm_num))
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [map_zero] at ha' hb'
    exact two_hop hz (east_ne n) ha' hb'
  rw [map_zero] at ha' hb'
  simpa only [shift,Equiv.swap_comm (ex n) 0] using two_hop hz (east_ne n).symm ha' hb'

end Bilayer.Triplet.Cluster.Diagram.Weighted
