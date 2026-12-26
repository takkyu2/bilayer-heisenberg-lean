module

public import Bilayer.Dynamic.Neighbors

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Averaging the local forms -/

theorem expect_if {I : Type} [Fintype I] (p : Prop) [Decidable p] (f h : I → ℝ) :
    (𝔼 i, if p then f i else h i) = if p then 𝔼 i, f i else 𝔼 i, h i := by
  by_cases hp : p <;> simp [hp]

variable {i j k l m r : Addr}

theorem sign_view (hn : 12 < side n) (p : Pose n) (hi : Near i) (hj : Near j) (hr : Near r) :
    signAt (view p i) (view p j) (view p r) = signAt i j r := by
  simp only [signAt,view_inj hn p hr hi,view_inj hn p hr hj]

theorem inj_site (g : ℝ) (hn : 12 < side n) (hi : Near i) (hj : Near j) (p : Pose n) :
   @Eq (Site (box n g)) (view p i) (view p j) ↔ i = j := view_inj hn p hi hj

theorem sign_site (g : ℝ) (hn : 12 < side n) (hi : Near i) (hj : Near j) (hr : Near r)
    (p : Pose n) :
    @signAt (Site (box n g)) _ (view p i) (view p j) (view p r) = signAt i j r := by
  simp only [signAt,inj_site g hn hr hi,inj_site g hn hr hj]

theorem mean_pair (hn : 12 < side n) (u : Wave (box n g)) (hi : Near i) (hj : Near j)
    (hk : Near k) (hl : Near l) :
    (𝔼 p, pairForm (oneD u) (twoD u) (view p i) (view p j) (view p k) (view p l)) =
      pairForm (S u) (F u) i j k l := by
  simp only [pairForm,inj_site g hn hi hk,inj_site g hn hj hl,
    inj_site g hn hi hl,inj_site g hn hj hk,expect_if,expect_neg_distrib,expect_sub_distrib,
    expect_const univ_nonempty,← mul_expect,S,F]

theorem mean_check (hn : 12 < side n) (u : Wave (box n g)) (r : Addr)
    (hi : Near i) (hj : Near j) (hk : Near k) (hl : Near l) :
    (𝔼 p, checkEdge (oneD u) (twoD u) (view p r) (view p i) (view p j) (view p k) (view p l)) =
      checkEdge (S u) (F u) r i j k l := by
  simp only [checkEdge,inj_site g hn hi hk,inj_site g hn hj hl,
    inj_site g hn hi hl,inj_site g hn hj hk,expect_if,expect_neg_distrib,expect_sub_distrib,
    expect_const univ_nonempty,← mul_expect,S,F]

theorem mean_mixed (hn : 12 < side n) (u : Wave (box n g))
    (hi : Near i) (hj : Near j) (hr : Near r) (hk : Near k) (hl : Near l) :
    (𝔼 p, mixed (oneD u) (twoD u) (view p i) (view p j) (view p r) (view p k) (view p l)) =
      mixed (S u) (F u) i j r k l := by
  simp only [mixed,sign_site g hn hi hj hr,expect_add_distrib,
    mean_check hn u r hi hj hk hl,← mul_expect]
  rfl

theorem mean_path (hn : 12 < side n) (u : Wave (box n g))
    (hi : Near i) (hj : Near j) (hk : Near k) (hl : Near l) (hm : Near m) :
    (𝔼 p, pathForm (oneD u) (twoD u) (view p i) (view p j) (view p k) (view p l) (view p m)) =
      pathForm (S u) (F u) i j k l m := by
  simp only [pathForm,expect_sub_distrib,mean_mixed hn u hi hj hm hk hl,
    mean_mixed hn u hi hj hl hk hm]

theorem mean_out (hn : 12 < side n) (u : Wave (box n g))
    (hi : Near i) (hj : Near j) (hk : Near k) (hl : Near l) (hm : Near m) :
    (𝔼 p, outForm (oneD u) (twoD u) (view p i) (view p j) (view p k) (view p l) (view p m)) =
      outForm (S u) (F u) i j k l m := by
  simp only [outForm,inj_site g hn hm hk,expect_if,sign_site g hn hi hj hk,
    sign_site g hn hi hj hl,mean_path hn u hi hj hk hl hm,← mul_expect]
  rfl

theorem mean_in (hn : 12 < side n) (u : Wave (box n g))
    (hi : Near i) (hj : Near j) (hk : Near k) (hl : Near l) (hm : Near m) :
    (𝔼 p, inForm (oneD u) (twoD u) (view p i) (view p j) (view p k) (view p l) (view p m)) =
      inForm (S u) (F u) i j k l m := by
  simp only [inForm,inj_site g hn hm hl,expect_if,expect_const univ_nonempty,
    mean_path hn u hi hj hl hk hm]

end Bilayer.Dynamic
