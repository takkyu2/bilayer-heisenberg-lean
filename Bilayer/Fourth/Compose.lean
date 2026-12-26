module

public import Bilayer.Fourth.Arm

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open scoped BigOperators
open Dynamic.Lin
variable {u : Wave (box n g)}
variable {a b c d e f x : Addr}


/-! # The signed list describes the second application of the excitation -/

def row (i j : Addr) :=
  branch j (fun k => if k=i then back i j else leaves i j k) ++
  (branch i (fun k => if k=j then [] else leaves j i k)).map Arm.minus

def tree := branch home (row home)

def part (u v : Wave P) (i j : Site P) :=
  fromSite j (fun k => 3 * prodR v (ownOrTwig i j k u)) -
  fromSite i (fun k => if k=j then 0 else 3 * prodR v (twig j i k u))

theorem read_part (u v : Wave P) {i j : Site P} (h : i ≠ j) :
    part u v i j = 3 * prodR v (deriv (current i j) u) := by
  simp only [part,fromSite,derive_current h,LinearMap.sum_apply,LinearMap.smul_apply,
    prodR_sum,prodR_scale,LinearMap.sub_apply,sub_right,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  split <;> try simp only [LinearMap.zero_apply,prodR_zero]
  all_goals ring

theorem read_row (hn : 12 < side n) (hg : 0 ≤ g) (p : Pose n) {j : Addr} (hj : Close 1 j)
    (v : Wave (box n g)) : prodR v (bundle u p (row home j)) =
      part u v (view p home) (view p j) := by
  erw [row,bundle_append,bundle_minus,← sub_eq_add_neg,sub_right,read_branch,read_branch,
    part,from_view hn hg,from_view hn hg]
  congr 1
  · refine fan_congr hj fun k hk => ?_
    have h := view_inj hn p (hk.near (by decide)) ((close_home 0).near (by decide))
    by_cases e : k = home
    · erw [ownOrTwig,ite_eq_left e,ite_eq_left (h.mpr e)]
      exact read_back p home j v
    · erw [ownOrTwig,ite_eq_right e,ite_eq_right (mt h.mp e)]
      exact read_leaves p home j k v
  · refine fan_congr (close_home 0) fun k hk => ?_
    have h := view_inj hn p (hk.near (by decide)) (hj.near (by decide))
    by_cases e : k = j
    · erw [ite_eq_left e,ite_eq_left (h.mpr e)]
      simp [bundle]
    · erw [ite_eq_right e,ite_eq_right (mt h.mp e)]
      exact read_leaves p j home k v

theorem read_tree (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (p : Pose n) : bundle u p tree = ((12:ℝ):ℂ) • L u (L u (X p.2 u)) := by
  have h (v : Wave (box n g)) : prodR v (bundle u p tree) =
      prodR v (((12:ℝ):ℂ) • L u (L u (X p.2 u))) := by
    rw [tree,read_branch]
    refine (fan_congr (close_home 0) (fun j hj => read_row hn hg p hj v)).trans ?_
    erw [← from_view hn hg,view_home,fromSite,
      show ((12:ℝ):ℂ) = (↑(3:ℝ):ℂ)*↑(4:ℝ) by norm_num,mul_smul,sum_deriv hu]
    simp only [prodR_scale,prodR_sum,mul_sum]
    exact sum_congr rfl fun d _ => by erw [read_part u v (nbr_ne _ _)]; ring
  apply sub_eq_zero.mp
  apply mass_zero
  rw [← prodR_self,sub_right,h,sub_self]

theorem data_four (u : Wave P) (i j : Site P) :
    data u i j 4 = prodR (L u (L u (X i u))) (L u (L u (X j u))) / 4 := by
  rw [data,pow_succ',pow_succ',pow_two,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,← L_symm,← L_symm]; rfl

theorem measure_four (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (p : Pose n) : 3 * prodR (bundle u p tree) (bundle u p tree) = 1728 * data u p.2 p.2 4 := by
  erw [read_tree hn hg hu,scale_left,prodR_scale,data_four]; ring


end Bilayer.Dynamic.Fourth
