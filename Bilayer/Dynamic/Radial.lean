module

public import Bilayer.Dynamic.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # One common normalization for all three moments -/

namespace Lin

def localLin (k : ℕ) (x : Addr) : Lin :=
  let y := orient (preferred x home home) x
  if k = 0 then mul 8 (s y home)
  else if k = 2 then mul 2 (compact (ztwo y))
  else compact (zthree y)

def radialLin (k : ℕ) : ℕ → Addr → Lin
  | 0, x => localLin k x
  | m+1, x => mul (-1) (radialLin k m (join x east) ++ radialLin k m (join x north) ++
      radialLin k m (join x west) ++ radialLin k m (join x south))

def row (k m : ℕ) (b : Bool) :=
  compact (if b then mul (-1) (radialLin k m vertical) else radialLin k m home)

theorem close_orient {x : Addr} (h : Close 4 x) (f : Frame) : Close 4 (orient f x) := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [Close,Pauli.Patch.Inside,orient,turnCell,and_comm] at h ⊢ <;> exact h

variable {u : Wave (box n g)} (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {k : ℕ} (hk : k=0 ∨ k=2 ∨ k=3)

include hn hg hu hk

theorem localLin_val {x : Addr} (h : Close 4 x) :
    val u (localLin k x) = 96 * around u k x := by
  let y := orient (preferred x home home) x
  have hy := close_orient h (preferred x home home)
  rw [← around_orient u k (preferred x home home)]
  rcases hk with rfl | rfl | rfl
  · simp only [localLin,ite_true,val_mul,val_s hu.1,← mean_zero hg hu]
    norm_num; ring
  · simp only [localLin,show ¬ (2:ℕ)=0 by decide,ite_false,ite_true,val_mul,val_compact,
      val_ztwo hn hu.1,← mean_two hn hg hu hy]
    norm_num; ring
  · simp only [localLin,show ¬ (3:ℕ)=0 by decide,show ¬ (3:ℕ)=2 by decide,
      ite_false,val_compact,val_zthree hn hu.1,← mean_three hn hg hu hy]

theorem radialLin_val {x : Addr} {m : ℕ} (hm : m ≤ 4) (h : Close (4-m) x) :
    val u (radialLin k m x) = 96 * radial (around u k) m x := by
  induction m generalizing x with
  | zero => exact localLin_val hn hg hu hk h
  | succ m ih =>
    have he : Close (4-m) (join x east) := by
      simp [Close,Pauli.Patch.Inside,join,east,abs_le] at h ⊢; omega
    have hw : Close (4-m) (join x west) := by
      simp [Close,Pauli.Patch.Inside,join,west,abs_le] at h ⊢; omega
    have hl : Close (4-m) (join x north) := by
      simp [Close,Pauli.Patch.Inside,join,north,abs_le] at h ⊢; omega
    have hs : Close (4-m) (join x south) := by
      simp [Close,Pauli.Patch.Inside,join,south,abs_le] at h ⊢; omega
    have ht : m ≤ 4 := by omega
    rw [radialLin,radial,val_mul,val_append,val_append,val_append,
      ih ht he,ih ht hl,ih ht hw,ih ht hs]
    push_cast
    ring

theorem row_val {m : ℕ} (hm : m ≤ 4) (b : Bool) :
    val u (row k m b) = 96 * 𝔼 p, symbol m b p * spectrum u p k := by
  rw [measured,row,val_compact,filtered]
  cases b
  · exact radialLin_val hn hg hu hk hm (close_home _)
  · have hv : Close (4-m) vertical := by simp [vertical,Close,Pauli.Patch.Inside]
    simp [radialLin_val hn hg hu hk hm hv]

end Lin
end Bilayer.Dynamic
