module

public import Bilayer.Dynamic.Overlap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Exact labels for scalar correlations

Packing uses the bijection between natural numbers and pairs of natural numbers.
Ordering and the choice of representative affect only how many terms combine. -/

def zig (a : ℤ) := if a < 0 then 2*a.natAbs-1 else 2*a.natAbs
def zag (a : ℕ) : ℤ := if a%2 = 0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)-1

@[simp] theorem zag_zig (a : ℤ) : zag (zig a) = a := by
  unfold zag zig
  split_ifs <;> omega

def addrCode (a : Addr) := 2 * Nat.pair (zig a.1.1) (zig a.1.2) + a.2.toNat

def addrRead (a : ℕ) : Addr :=
  let p := (a/2).unpair
  ((zag p.1,zag p.2),a%2 == 1)

@[simp] theorem addrRead_code (a : Addr) : addrRead (addrCode a) = a := by
  rcases a with ⟨⟨a,b⟩,_|_⟩ <;>
    simp [addrRead,addrCode,show ∀ x : ℕ, (2*x+1)/2=x from fun x => by omega]

def codeS (x : Addr) := 2*addrCode x + 1
def codeF (x y z : Addr) := 2*Nat.pair (addrCode x) (Nat.pair (addrCode y) (addrCode z)) + 2

def obs (u : Wave (box n g)) (m : ℕ) : ℝ :=
  if m = 0 then 1
  else if m%2 = 1 then S u home (addrRead (m/2))
  else
    let z := (m/2-1).unpair
    F u home (addrRead z.1) (addrRead z.2.unpair.1) (addrRead z.2.unpair.2)

@[simp] theorem obs_unit (u : Wave (box n g)) : obs u 0 = 1 := by simp [obs]

@[simp] theorem obs_codeS (u : Wave (box n g)) (x : Addr) : obs u (codeS x) = S u home x := by
  simp [obs,codeS,show ∀ x : ℕ, (2*x+1)/2=x from fun x => by omega]

@[simp] theorem obs_codeF (u : Wave (box n g)) (x y z : Addr) :
    obs u (codeF x y z) = F u home x y z := by
  simp [obs,codeF]

def axisScore (j k l : ℤ) :=
  let a := if j ≠ 0 then j else if k ≠ 0 then k else l
  let z := if a < 0 then -1 else 1
  (Nat.pair (zig (z*j)) (Nat.pair (zig (z*k)) (zig (z*l))),decide (a < 0))

def preferred (x y z : Addr) : Frame :=
  let a := axisScore x.1.1 y.1.1 z.1.1
  let b := axisScore x.1.2 y.1.2 z.1.2
  if a.1 < b.1 then (true,b.2,a.2) else (false,a.2,b.2)

@[simp] theorem rev_self (i : Addr) : join (rev i) i = home := by simp [home,join,rev]

def lineKey (i j : Addr) :=
  let x := join (rev i) j
  codeS (orient (preferred x home home) x)

theorem obs_line (u : Wave (box n g)) (i j : Addr) :
    obs u (lineKey i j) = S u i j := by
  have h (f : Frame) := S_orient u f home (join (rev i) j)
  have e := S_join u (rev i) i j
  simp only [orient_home] at h
  rw [rev_self] at e
  simp only [lineKey,obs_codeS,h,e]

def frameKey (i j k l : Addr) :=
  let x := join (rev i) j
  let y := join (rev i) k
  let z := join (rev i) l
  let f := preferred x y z
  codeF (orient f x) (orient f y) (orient f z)

theorem obs_frame (u : Wave (box n g)) (i j k l : Addr) :
    obs u (frameKey i j k l) = F u i j k l := by
  have h (f : Frame) := F_orient u f home (join (rev i) j) (join (rev i) k) (join (rev i) l)
  have e := F_join u (rev i) i j k l
  simp only [orient_home] at h
  rw [rev_self] at e
  simp only [frameKey,obs_codeF,h,e]

end Bilayer.Dynamic
