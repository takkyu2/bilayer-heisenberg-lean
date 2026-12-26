module

public import Bilayer.Dynamic.Mean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The five weighted steps in a moving frame -/

def fan (g : ℝ) (x : Addr) (H : Addr → ℝ) :=
  g*H (join x vertical) + H (join x east) + H (join x north) +
    H (join x west) + H (join x south)

theorem along (hn : 12 < side n) (hg : 0 ≤ g) (i : Mode n) (H : Site (box n g) → ℝ) :
    fromSite i H = g*H (place i vertical) + H (place i east) +
       H (place i north) + H (place i west) + H (place i south) := by
  have hp : n ≠ 0 := by unfold side at hn; omega
  have hw : wrap n (-1,0) = -ex n := by
    change wrap n (-(1,0)) = -wrap n (1,0)
    rw [map_neg]
  have hs : wrap n (0,-1) = -ey n := by
    change wrap n (-(0,1)) = -wrap n (0,1)
    rw [map_neg]
  have h : (box n g).w = fun d => if d=0 then g else 1 := by
    simp [box,cost,hp,max_eq_left hg]
  rcases i with ⟨r,_|_⟩ <;>
    simp [fromSite,h,Fin.sum_univ_five,nbr_disp,disp,place,east,west,north,south,vertical,hw,hs,
      ← sub_eq_add_neg,show wrap n (1,0) = ex n from rfl,show wrap n (0,1) = ey n from rfl]
  abel

theorem from_view (hn : 12 < side n) (hg : 0 ≤ g) (p : Pose n) (x : Addr)
    (H : Site (box n g) → ℝ) :
    fromSite (view p x) H = fan g x (fun y => H (view p y)) := by
  rw [along hn hg,fan]
  have h := sum_plane p.1 (fun y => H (place (view p x) y))
  simp only [view,orient_join,place_join,orient_vertical] at h ⊢
  linarith only [h]

theorem expect_fan (x : Addr) (H : Pose n → Addr → ℝ) :
    (𝔼 p, fan g x (H p)) = fan g x (fun y => 𝔼 p, H p y) := by
  simp only [fan,expect_add_distrib,← mul_expect]

def Close (r : ℕ) (x : Addr) := Pauli.Patch.Inside r x.1

theorem Close.near {r : ℕ} {x : Addr} (h : Close r x) (hr : r ≤ 6) : Near x := by
  simp only [Near,Close,Pauli.Patch.Inside] at h ⊢
  omega

theorem close_home (r : ℕ) : Close r home := by simp [Close,Pauli.Patch.Inside,home]

theorem fan_congr {r : ℕ} {x : Addr} (hx : Close r x) {U V : Addr → ℝ}
    (h : ∀ y, Close (r+1) y → U y = V y) : fan g x U = fan g x V := by
  unfold fan
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · rw [h]; simpa [Close,Pauli.Patch.Inside,vertical,join] using
            (show Close (r+1) x from by simp only [Close,Pauli.Patch.Inside] at *; omega)
        · apply h; simp [Close,Pauli.Patch.Inside,join,east,abs_le] at *; omega
      · apply h; simp [Close,Pauli.Patch.Inside,join,north,abs_le] at *; omega
    · apply h; simp [Close,Pauli.Patch.Inside,join,west,abs_le] at *; omega
  · apply h; simp [Close,Pauli.Patch.Inside,join,south,abs_le] at *; omega

end Bilayer.Dynamic
