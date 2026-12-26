module

public import Bilayer.Gates.Deep.Products

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

namespace Deep

variable {L : List ℕ} {i j k : R}

theorem hit_slice (hi : k ≠ i) (a : Color) (x : Poly R) :
    hit k (slice i a x) = slice i a (hit k x) := by
  ext u
  simp only [hit_apply,slice_apply,mem_occ,update_of_ne hi]
  split_ifs <;> rfl

theorem trace_filled (hi : k ≠ i) (hj : k ≠ j) (hx : Filled k x) :
    Filled k (trace z i j x) := by
  simp only [Filled, trace, LinearMap.smul_apply,trace_eq,map_smul,map_sum,hit_slice hj,
    hit_slice hi,show hit k x = x from hx]

theorem unmarked_ends (hd : allowed c L) (hc : c.Fits n) (k : ℕ) (hk : k ∈ L) :
    wrap n (pt k) ≠ 0 ∧ wrap n (pt k) ≠ ex n := by
  have h := List.all_eq_true.mp hd k hk
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have hl := left_visible hc k h.1.1
  have hr := right_visible hc k h.1.1
  rw [pt_origin,map_zero] at hl
  rw [pt_right] at hr
  exact ⟨mt hl.mp h.1.2, mt hr.mp h.2⟩

def record (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ) (f : Item → Item → Item)
    (a b : Item) : Annotated :=
  ⟨rebill L fee f a b,fun s => subtotal L (fee s) (tickets s L a) (tickets s L b)⟩

def joinLedger (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ) (f : Item → Item → Item)
    (X Y : Plan) : Ledger :=
  X.flatMap fun a => Y.map (record L fee f a)

theorem join_terms (L : List ℕ) (fee : Units → ℕ → ℕ → ℕ) (f : Item → Item → Item)
    (X Y : Plan) : terms (joinLedger L fee f X Y) = couple (rebill L fee f) X Y := by
  simp [terms,joinLedger,couple,List.map_flatMap,comp_def,record]

theorem support_product (hr : Domain s z t) (n : ℕ) (L : List ℕ) (X Y : Plan) :
    Supported s n z t (joinLedger L (fun _ => productFee) timesItem X Y) := by
  intro w hw
  obtain ⟨a,_,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hw
  change Rates _ _ (subtotal L productFee _ _) ((timesItem a b).eval n z t)
  rw [eval_product]
  refine products (unrestricted hr L n a) (unrestricted hr L n b) id productFee
    rfl (fun _ _ => rfl) (fun _ _ _ h => h) ?_
  intro i j u v _ _ ha hb
  exact (total_mul ..).trans ((mul_le_mul ha hb (total_nonneg _) (cash_nonneg _)).trans
    (cash_product ..))

theorem support_contract (hc : c.Fits n) (hr : Domain s z t) (hd : allowed c L)
    (hx : AtSide c 0 east V) (hy : AtSide c east 0 W) :
    Supported s n z t (joinLedger L contractBill Weighted.erase V W) := by
  intro w hw
  obtain ⟨a,ha,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  have hp := pay_side hr hc L (hx _ ha) (.inr rfl)
  have hq := pay_side hr hc L (hy _ hb) (.inl rfl)
  rw [map_zero] at hp hq
  change Rates _ _ (subtotal L (contractBill s) _ _) ((Weighted.erase a b).eval n z t)
  rw [eval_erase hc hr.pos t (hx _ ha) (hy _ hb)]
  refine products hp hq (trace z 0 (ex n)) (contractBill s) (map_zero _) (map_add _) ?_ ?_
  · intro k hk u hu
    have he := unmarked_ends hd hc k hk
    exact trace_filled he.1 he.2 hu
  exact fun h k hu hv => (bond hr h k hu hv).1

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
