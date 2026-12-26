module

public import Bilayer.Weighted.Hop

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Charging the same-endpoint terms -/

variable {p r : Cell}

theorem paid_around (hc : c.Fits n) (hz : 0 < z) (hd : Direction p r)
    (ha : a.Side c p r) (hb : b.Side c p r) (hu : a.Paid s n z t) (hv : b.Paid s n z t) :
    (around a b).Paid s n z t := by
  rw [Item.Paid,eval_around hc hz t ha.1 hb.1]
  refine (hop_price hc hz hd ha hb hu hv).trans ?_
  simpa only [Nat.cast_ofNat,around,fuse] using cash_ratio ((timesItem a b).price s) 817 500 (by norm_num)

theorem paid_along (hc : c.Fits n) (hz : 0 < z) (hd : Direction p r)
    (ha : a.Side c p r) (hu : a.Paid s n z t) : (along a).Paid s n z t := by
  rw [Item.Paid,eval_along hc hz t ha.1]
  have hx := hop_price hc hz hd ha ha hu hu
  rw [← two_smul ℂ,total_smul,Complex.norm_ofNat] at hx
  refine le_trans ?_ (cash_ratio ((timesItem a a).price s) 817 1000 (by norm_num))
  push_cast
  linarith only [hx]

theorem paid_hops (hc : c.Fits n) (hz : 0 < z) (hd : Direction p r)
    (ha : AtSide c p r X) (hu : Paid s n z t X) : Paid s n z t (hops X) := by
  induction X with
  | nil => intro e he; simp [hops] at he
  | cons a X ih =>
    simp only [AtSide,Paid,List.forall_mem_cons] at ha hu
    rw [hops]
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact paid_along hc hz hd ha.1 hu.1
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact paid_around hc hz hd ha.1 (ha.2 e he) hu.1 (hu.2 e he)
    exact ih ha.2 hu.2 b h

end Bilayer.Triplet.Cluster.Diagram.Weighted
