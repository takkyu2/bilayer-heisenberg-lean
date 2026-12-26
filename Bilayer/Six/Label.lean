module

public import Bilayer.Six.Mean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-- Six-site observables are stored separately from the existing pair labels. -/
def code (b c d e f : Addr) : ℕ :=
  Nat.pair (Nat.pair (addrCode b) (addrCode c))
    (Nat.pair (addrCode d) (Nat.pair (addrCode e) (addrCode f)))

def read (u : Wave (box n g)) (k : ℕ) : ℝ :=
  let x := k.unpair.1.unpair
  let y := k.unpair.2.unpair
  T u home (addrRead x.1) (addrRead x.2) (addrRead y.1)
    (addrRead y.2.unpair.1) (addrRead y.2.unpair.2)

@[simp] theorem read_code (u : Wave (box n g)) (b c d e f : Addr) :
    read u (code b c d e f) = T u home b c d e f := by
  simp [read,code]

def score (j k l m n : ℤ) :=
  let a := if j ≠ 0 then j else if k ≠ 0 then k else if l ≠ 0 then l else if m ≠ 0 then m else n
  let z := if a < 0 then -1 else 1
  (Nat.pair (Nat.pair (zig (z*j)) (zig (z*k)))
    (Nat.pair (zig (z*l)) (Nat.pair (zig (z*m)) (zig (z*n)))),decide (a < 0))

def turnTo (b c d e f : Addr) : Frame :=
  let x := score b.1.1 c.1.1 d.1.1 e.1.1 f.1.1
  let y := score b.1.2 c.1.2 d.1.2 e.1.2 f.1.2
  if x.1 < y.1 then (true,y.2,x.2) else (false,x.2,y.2)

def basic (a b c d e f : Addr) :=
  let q := join (rev a)
  let h := turnTo (q b) (q c) (q d) (q e) (q f)
  code (orient h (q b)) (orient h (q c)) (orient h (q d)) (orient h (q e)) (orient h (q f))

theorem read_basic (u : Wave (box n g)) (a b c d e f : Addr) :
    read u (basic a b c d e f) = T u a b c d e f := by
  have h (r : Frame) := T_orient u r home (join (rev a) b)
    (join (rev a) c) (join (rev a) d) (join (rev a) e) (join (rev a) f)
  have h' := T_join u (rev a) a b c d e f
  simp only [orient_home] at h
  rw [rev_self] at h'
  simp only [basic,read_code,h,h']

theorem read_lower {i j : ℕ} {t : ℝ} (hi : read u i = t) (hj : read u j = t) :
    read u (lower i j) = t := by
  unfold lower
  split <;> assumption

end Bilayer.Dynamic.Six
