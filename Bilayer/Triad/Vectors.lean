module

public import Bilayer.Triad.Shared

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

abbrev Family (n : ℕ) (g : ℝ) := Pose n → Wave (box n g)

variable (u : Wave (box n g))

def atom (i : Addr) : Family n g := fun p => X (view p i) u
def edge (i j : Addr) : Family n g := fun p => current (view p i) (view p j) u
def spin (i a b : Addr) : Family n g := fun p => X (view p i) (scalar (view p a) (view p b) u)

def form (v w : Family n g) := 𝔼 p, 3 * prodR (v p) (w p)

theorem swap (v w : Family n g) : form v w = form w v :=
  expect_congr rfl fun _ _ => congrArg _ (prodR_comm _ _)

theorem pos (v : Family n g) : 0 ≤ form v v := by
  apply expect_nonneg
  intro p _
  rw [prodR_self]
  exact mul_nonneg (by norm_num) (mass_nonneg _)

theorem minus (v w x : Family n g) : form (v-w) x = form v x - form w x := by
  simp only [form,Pi.sub_apply,sub_left,mul_sub,expect_sub_distrib]

theorem exchange_eq (i j a b c d : Addr) :
    form (spin u i a b) (spin u j c d) = form (spin u j a b) (spin u i c d) :=
  expect_congr rfl fun _ _ => congrArg _ (exchange ..)

theorem spin_commute (i a b : Addr) : spin u i a b = spin u i b a := by
  funext p
  erw [spin,spin,scalar_comm]

variable {u} {i j a b c d : Addr}
variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn in
theorem repeated_site (hi : Near i) (hj : Near j) (h : i ≠ j) :
    spin u i i j = atom u j - edge u i j := by
  funext p
  exact touch (apart hn hi hj h p) u

include hg hu

theorem atom_atom (i j : Addr) : form (atom u i) (atom u j) = S u i j := by
  obtain ⟨z,hz,h⟩ := alignment hg hu
  unfold form atom S
  apply expect_congr rfl
  intro p _
  erw [X_adj,three_axes hz h h]
  rfl

theorem atom_spin (i j a b : Addr) :
    form (atom u i) (spin u j a b) = F u i j a b := by
  obtain ⟨z,hz,h⟩ := alignment hg hu
  unfold form atom spin F
  apply expect_congr rfl
  intro p _
  erw [X_adj,three_axes hz h (h.scalar' ..),← scalar_adj]
  rfl

include hn

theorem edge_atom (hi : Near i) (hj : Near j) (ha : Near a) (h : i ≠ j) :
    form (edge u i j) (atom u a) = signAt i j a * S u i j := by
  obtain ⟨z,hz,he⟩ := alignment hg hu
  rw [S,mul_expect]
  refine expect_congr rfl fun p _ => ?_
  erw [edge,atom,current_test hz he (apart hn hi hj h p),sign_site g hn hi hj ha p]

theorem edge_spin (hi : Near i) (hj : Near j) (ha : Near a) (hb : Near b) (hc : Near c)
    (h : i ≠ j) (e : b ≠ c) (f : a ≠ b) (k : a ≠ c) :
    form (edge u i j) (spin u a b c) = mixed (S u) (F u) i j a b c := by
  obtain ⟨z,hz,he⟩ := alignment hg hu
  rw [← mean_mixed hn u hi hj ha hb hc]
  exact expect_congr rfl fun p _ =>
    current_mixed hz he (apart hn hi hj h p) (apart hn hb hc e p)
      (apart hn ha hb f p) (apart hn ha hc k p)

theorem edge_edge (hi : Near i) (hj : Near j) (ha : Near a) (hb : Near b)
    (h : i ≠ j) (e : a ≠ b) :
    form (edge u i j) (edge u a b) = pairForm (S u) (F u) i j a b := by
  obtain ⟨z,hz,he⟩ := alignment hg hu
  rw [← mean_pair hn u hi hj ha hb]
  exact expect_congr rfl fun p _ =>
    calc_pair hz he hu.1 (apart hn hi hj h p) (apart hn ha hb e p)

end Bilayer.Dynamic.Triad
