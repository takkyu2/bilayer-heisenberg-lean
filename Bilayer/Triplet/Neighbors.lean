module

public import Bilayer.Triplet.Axes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # The four neighbors of an occupied rung -/

def contact (i : Rung n) (d : Bool × Bool) :=
  if d.2 then i + lattice n d.1 else i - lattice n d.1

theorem contact_ne (i : Rung n) (d : Bool × Bool) : i ≠ contact i d := by
  unfold contact
  split
  · exact site_ne _ _
  exact fun h => lattice_ne_zero _ _ (sub_eq_self.mp h.symm)

theorem contact_inj (hn : 0 < n) (i : Rung n) : Function.Injective (contact i) := by
  rintro ⟨a,_|_⟩ ⟨b,_|_⟩ he
  · change i - lattice n a = i - lattice n b at he
    exact Prod.ext (edge_unique hn i i a b
      (.inl ⟨rfl,congrArg (i + ·) (sub_right_inj.mp he)⟩)).2 rfl
  · change i - lattice n a = i + lattice n b at he
    have hh := edge_unique hn i (i - lattice n a) b a
      (.inr ⟨(sub_add_cancel ..).symm,he.symm⟩)
    exact (contact_ne i (a,false) hh.1).elim
  · change i + lattice n a = i - lattice n b at he
    have hh := edge_unique hn i (i - lattice n b) a b
      (.inr ⟨(sub_add_cancel ..).symm,he⟩)
    exact (contact_ne i (b,false) hh.1).elim
  exact Prod.ext (edge_unique hn i i a b (.inl ⟨rfl,he⟩)).2 rfl

def links (i : Rung n) := univ.image (contact i)

theorem link_ne {i j : Rung n} (hj : j ∈ links i) : i ≠ j := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp hj
  exact contact_ne _ _

theorem link_add (i : Rung n) (a : Bool) : i + lattice n a ∈ links i :=
  mem_image.mpr ⟨(a,true),mem_univ _,rfl⟩

theorem link_sub (i : Rung n) (a : Bool) : i ∈ links (i + lattice n a) :=
  mem_image.mpr ⟨(a,false),mem_univ _,add_sub_cancel_right ..⟩

theorem link_count (hn : 0 < n) (i : Rung n) : (links i).card = 4 := by
  rw [links,card_image_of_injective _ (contact_inj hn i),card_univ]; decide

theorem sum_links {M : Type*} [AddCommMonoid M] (hn : 0 < n) (i : Rung n) (f : Rung n → M) :
    ∑ j ∈ links i, f j = ∑ a : Bool, (f (i + lattice n a) + f (i - lattice n a)) := by
  rw [links,sum_image (contact_inj hn i).injOn,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]; rfl

theorem roots (hn : 0 < n) (f : Rung n → Rung n → ℝ) :
    (∑ i, ∑ a, (f i (i+lattice n a) + f (i+lattice n a) i)) =
    ∑ i, ∑ j ∈ links i, f i j := by
  simp only [sum_links hn,sum_add_distrib]
  congr 1
  rw [sum_comm,sum_comm (f:=fun i a => f i (i - lattice n a))]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (lattice n a)) _ _ fun i => ?_
  simp

theorem source_links (hn : 0 < n) (hz : 0 < z) (u : ℝ) (i : Rung n) :
    hit i (source z u n) = ∑ j ∈ links i, deposit z u i j := by
  rw [source_local hz,sum_links hn]
  refine sum_congr rfl fun a _ => ?_
  rw [deposit_swap (show i-lattice n a ≠ i by
    intro he; exact lattice_ne_zero n a (sub_eq_self.mp he))]

theorem link_deposit (hn : 0 < n) (hz : 0 < z) (u : ℝ) {i j : Rung n}
    (hj : j ∈ links i) : hit j (hit i (source z u n)) = deposit z u i j := by
  rw [source_links hn hz,map_sum,sum_eq_single_of_mem j hj]
  · rw [deposit,map_smul,hit_seed hz (link_ne hj),ite_eq_left (.inr rfl)]
  intro k hk he
  rw [deposit,map_smul,hit_seed hz (link_ne hk),ite_eq_right
    (not_or.mpr ⟨(link_ne hj).symm,he.symm⟩),smul_zero]

theorem link_joint (hn : 0 < n) (hz : 0 < z) (u t : ℝ) {i j : Rung n}
    (hj : j ∈ links i) :
    hit j (deviation z u n t i) =
      joint i j (scaled z n t) + deposit z u i j := by
  rw [deviation,map_add,link_deposit hn hz u hj]; rfl

theorem link_common (hz : 0 < z) (u : ℝ) (ht : 0 ≤ t) {i j : Rung n} (hj : j ∈ links i) :
    jointSize z u (scaled z n t) i j = common z u (scaled z n t) := by
  have h := link_ne hj
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change jointSize _ _ _ i (i - lattice n a) = _
    change i ≠ i - lattice n a at h
    rw [jointSize,joint_symm (scaled_vac z n ht),deposit_swap h]
    have he := common_eq hz u ht (i-lattice n a) a
    rw [sub_add_cancel] at he
    exact he
  exact common_eq hz u ht i a


theorem link_single (hn : 0 < n) (hz : 0 < z) (u t : ℝ)
    {i j : Rung n} (hj : j ∈ links i) :
    single i j (scaled z n t) = away j (deviation z u n t i) -
      ∑ k ∈ (links i).erase j, deposit z u i k := by
  rw [deviation,map_add,away_eq j (hit _ _),link_deposit hn hz _ hj,
    source_links hn hz,← add_sum_erase _ _ hj]
  unfold single
  abel

theorem star_pieces (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (ht : 0 ≤ t) (i : Rung n)
    {r : ℝ} (hr : deviationSize z u n t ≤ r) (j : Rung n) (hj : j ∈ links i) :
    let x := scaled z n t
    let b := common z u x
    total (away j (deviation z u n t i)) ≤ r-b ∧
      total (single i j x) ≤ 3*stake z u+(r-b) ∧
      total (joint i j x) ≤ stake z u+b := by
  let x := scaled z n t
  let b := common z u x
  have hb : total (joint i j x + deposit z u i j) = b := link_common hz u ht hj
  have hd := deposit_le hz hu (link_ne hj)
  have he : total (away j (deviation z u n t i)) ≤ r-b := by
    apply le_sub_iff_add_le.mpr
    rw [← hb,← link_joint hn hz u t hj,← total_split,deviation_site hz u ht]
    exact hr
  have hh : total (∑ k ∈ (links i).erase j, deposit z u i k) ≤ 3*stake z u := by
    refine (total_sum _ _).trans ?_
    refine (sum_le_sum (fun k hk => deposit_le hz hu (link_ne (mem_erase.mp hk).2))).trans_eq ?_
    rw [sum_const,card_erase_of_mem hj,link_count hn]; norm_num
  refine ⟨he,?_,?_⟩
  · rw [link_single hn hz u t hj]
    exact (total_sub _ _).trans ((add_le_add he hh).trans_eq (add_comm ..))
  have h := total_sub (joint i j x + deposit z u i j) (deposit z u i j)
  rw [add_sub_cancel_right,hb] at h
  exact h.trans ((add_le_add le_rfl hd).trans_eq (add_comm ..))

end Bilayer.Triplet
