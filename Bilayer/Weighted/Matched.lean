module

public import Bilayer.Weighted.Endpoints

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # A combined swap and trace for distinct endpoints -/

def erase (a b : Item) := reduce (timesItem a b)
  fun s => s.Q * (timesItem a b).price s / s.P + 1

def scatter (a b : Item) :=
  fuse (rot (timesItem a b)) (negate (timesItem seedItem (erase a b))) fun s =>
    289 * (timesItem a b).price s / 250 + 1

theorem eval_erase (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (ha : a.Side c 0 east) (hb : b.Side c east 0) :
    (erase a b).eval n z t = trace z 0 (ex n) (a.eval n z t * b.eval n z t) := by
  rw [erase,eval_reduce hc hz t (ha.pair hb),eval_product]

theorem eval_scatter (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (ha : a.Side c 0 east) (hb : b.Side c east 0) :
    (scatter a b).eval n z t =
      shift 0 (ex n) (a.eval n z t * b.eval n z t) -
      cord z 0 (ex n) * trace z 0 (ex n) (a.eval n z t * b.eval n z t) := by
  have he : (rot (timesItem a b)).deg = (negate (timesItem seedItem (erase a b))).deg :=
    (Nat.zero_add _).symm
  rw [scatter,eval_fuse _ _ _ _ he,eval_rot hc hz t (ha.pair hb).1,eval_product,
    eval_negate,eval_product,eval_seed,eval_erase hc hz t ha hb,sub_eq_add_neg]

theorem matched (hc : c.Fits n) (hr : Domain s z t)
    (ha : a.Side c 0 east) (hb : b.Side c east 0)
    (hu : a.Paid s n z t) (hv : b.Paid s n z t) :
    (erase a b).Paid s n z t ∧ (scatter a b).Paid s n z t := by
  have h₁ := ha.one hc hr.pos t (Or.inr rfl)
  have h₂ := hb.one hc hr.pos t (Or.inl rfl)
  rw [map_zero] at h₁ h₂
  let T := a.eval n z t * b.eval n z t
  have h : Filled 0 T := h₁.1.mul _
  have h' : Filled (ex n) T := h₂.1.mul_right _
  have hd : trace z 0 (ex n) T = (-2:ℂ) • away 0 (pairOp z 0 (ex n) T) := by
    rw [trace,LinearMap.smul_apply,pair_return hr.pos (east_ne n) h h',smul_smul]
    congr 1; ring
  have hu' := match_prod hr.pos (east_ne n) h₁.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.1
  have hx : total (a.eval n z t) * total (b.eval n z t) ≤ cash ((timesItem a b).price s) :=
    (mul_le_mul hu hv (total_nonneg _) (cash_nonneg _)).trans (cash_product ..)
  constructor
  · rw [Item.Paid,eval_erase hc hr.pos t ha hb,hd,total_smul,norm_neg,Complex.norm_ofNat]
    refine le_trans ?_ (cash_ratio _ _ _ hr.p)
    have hw : (s.Q:ℝ)/s.P = 2 * (1/(6*q z)) := by
      rw [show (s.Q:ℝ)/s.P = s.share⁻¹ from (inv_div ..).symm,← hr.val]
      have := q_pos hr.pos
      field_simp
      ring
    rw [hw,mul_assoc]
    refine mul_le_mul_of_nonneg_left (hu'.1.trans ?_) (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by have := q_pos hr.pos; positivity)
  have hs : shift 0 (ex n) T - cord z 0 (ex n) * trace z 0 (ex n) T =
      (2:ℂ) • hit 0 (pairOp z 0 (ex n) T) := by
    have he := double_exchange hr.pos (east_ne n) h h'
    rw [neg_smul] at hd
    have ha := congrArg (fun w => (2:ℂ) • w) (split_hit 0 (pairOp z 0 (ex n) T))
    simp only [smul_add] at ha
    rw [← ha] at he
    linear_combination (norm := abel) -he + hd
  rw [Item.Paid,eval_scatter hc hr.pos t ha hb,hs,total_smul,Complex.norm_ofNat]
  refine le_trans ?_ (cash_ratio ((timesItem a b).price s) 289 250 (by norm_num))
  push_cast
  have hm := hu'.2
  rw [mul_assoc] at hm
  unfold T
  linarith only [hm,hx]

end Bilayer.Triplet.Cluster.Diagram.Weighted
