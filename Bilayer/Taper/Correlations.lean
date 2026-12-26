module

public import Bilayer.Flips.Mean
public import Bilayer.Signal.Margin

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Signal.Signed
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # Non-symmetric bounds for two distinct bonds

In Pauli units the dot product on two sites is 1−2d, where d=1−swap.
For disjoint bonds d and e, the product plus 3 is the sum of the square
of 2−d−e and 2de. The second summand is positive by commutation. -/

theorem one_upper {v : Wave P} (hv : mass v = 1) {i j : Site P} (h : i ≠ j) :
    oneD v i j ≤ 1 := by
  rw [oneD,avg,scalar_dif h,sub_right,sub_right,prodR_self,hv]
  linarith only [dif_nonneg i j v]

theorem two_lower {v : Wave P} (hv : mass v = 1) {i j k l : Site P}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    -3 ≤ twoD v i j k l := by
  have hd := dif_nonneg k l (dif i j v)
  rw [← dif_disjoint hik hil hjk hjl,dif_pair,← dif_adj] at hd
  have hh := prodR_nn (v+v-dif i j v-dif k l v)
  rw [twoD,scalar_dif hij,scalar_dif hkl]
  simp only [sub_left,sub_right,add_left,add_right,prodR_comm (dif i j v) v,
    prodR_comm (dif k l v) v,prodR_comm (dif k l v) (dif i j v),dif_pair,prodR_self v,hv] at hh ⊢
  linarith only [hh,hd]

def sites (x y z : Addr) : Bool :=
  Lin.near x && Lin.near y && Lin.near z &&
    decide (home ≠ x ∧ home ≠ y ∧ home ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)

variable {u : Wave (box n g)} {x y z : Addr}

theorem center : Near home := by norm_num [Near,home,Pauli.Patch.Inside]

theorem four_lower (hn : 12 < side n) (hu : mass u = 1) (hs : sites x y z) :
    -3 ≤ F u home x y z := by
  simp only [sites,Bool.and_eq_true,Lin.near_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,a,b,c,d,e,f⟩ := hs
  apply le_expect univ_nonempty
  intro p _
  exact two_lower hu (apart hn center hx a p) (apart hn center hy b p)
    (apart hn center hz c p) (apart hn hx hy d p) (apart hn hx hz e p) (apart hn hy hz f p)

def small (x : Addr) : Bool := Lin.near x && decide (home ≠ x)

theorem pair_upper (hn : 12 < side n) (hu : mass u = 1) (hs : small x) :
    S u home x ≤ 1 := by
  simp only [small,Bool.and_eq_true,Lin.near_eq,decide_eq_true_eq] at hs
  exact expect_le univ_nonempty fun p _ => one_upper hu (apart hn center hs.1 hs.2 p)

theorem sign_lower (hg : 0 ≤ g) (hu : Ground (box n g) u) (hs : x.2 = false) :
    0 ≤ S u home x := by
  simpa [Flips.sideSign,home,hs] using Flips.simple hg hu home x

theorem sign_upper (hg : 0 ≤ g) (hu : Ground (box n g) u) (hs : x.2 = true) :
    S u home x ≤ 0 := by
  simpa [Flips.sideSign,home,hs] using Flips.simple hg hu home x

end Bilayer.Signal.Signed
