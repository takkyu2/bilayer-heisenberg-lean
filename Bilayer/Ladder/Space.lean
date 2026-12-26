module

public import Bilayer.Ladder.Transit64

/-! The second multiplication uses signed 224-bit lanes. For up to
64 physical slices and 64 virtual indices it still has room for
every intermediate sum. Adapted from XXZ.Sheet.Strip.Propagate and
Bilayer.Ladder.Room, with the rounding estimates left unchanged. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Strip.Lanes
open Matrix Finset

variable {r n k d : ℕ} {p q z : Rows} {ts us vs ys : Slices}

theorem secondPassWide (hk : k ≤ 64) (hr : r ≤ 64) (hd : r*n ≤ 2^d)
    (ht : ts.length = k) (hu : us.length = k) (hl : ∀ u ∈ us, u.length = r)
    (hy : List.Forall₂ (Mid r n d p) ts vs) (he : fuseTest r n d us vs z = true)
    (hq : restore r n z = q) : Pass r n k p ts us q := by
  obtain ⟨ys,hy₀,hy₁,hy₂,hy₃⟩ := Mid.collect hy
  have h₀ : ys.length = k := hy₀.trans ht
  have hb : k*r ≤ 4096 := Nat.mul_le_mul hk hr
  have hc : (↑(k*r:ℕ):ℤ) * ((offset 52:ℤ) * offset 160) < offset 224 := by
    have hh : (↑(k*r:ℕ):ℤ) ≤ 4096 := by exact_mod_cast hb
    norm_num [offset]
    omega
  have h₁ : ys.flatten.length = k*r := by rw [stack_length hy₁,h₀]
  have h₂ := RoundedProduct.checked (by decide : 0 < 52) (by decide : 0 < 160)
    (by decide : 160 ≤ 224) hd (columns_length hl 52 r) h₁
    (by omega : k*r*2^52 < 2^224) hc hy₂ (by decide : 0 < 96) (by decide : 100+96 ≤ 224) he
  have hd' : r ≤ 2^7 := by omega
  subst q
  refine ⟨turnRows_length h₂.length hd' _,fun a i j => ?_⟩
  rw [restore,plane_turn _ h₂.length hd',Matrix.transpose_apply,plane_eq,h₂.equal,
    block_product hl hy₁ hu h₀, Matrix.sum_apply,propagate,Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  have hf := hy₃ f (ht.symm ▸ f.isLt) a
  have hx : (matrix r r 52 (us[f.val]?.getD []) *
        matrix r (r*n) 160 (ys[f.val]?.getD [])) j (address i a) =
      (tapped r us f * plane r n 160 (ys[f.val]?.getD []) a) j i := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [hx,hf,← Matrix.transpose_apply (tapped r us f * _),
    Matrix.transpose_mul,Matrix.transpose_transpose]
  rfl

end SquareBand.Strip.Lanes

namespace SquareBand.Film
open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer SquareBand.Strip.Lanes

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

variable {ι : X ≃ Fin k} {T U : X → Mat (Fin r)}

omit [DecidableEq X] in
theorem Print.inspectedWide (ht : Print r e ι T ts) (hu : Print r e ι U us) (hr : r ≤ 64)
    (hk : k ≤ 64) (hg : r*n ≤ 2^g) (hp : p.length = r) (hi : inspect r n g p ts us = true) :
    Pass r n k p ts us (promote r n g p ts us) :=
  secondPassWide hk hr hg ht.length hu.length hu.width
    (fronts_mid (by omega) hg hp ht.width) hi rfl

omit [DecidableEq X] in
theorem Print.gaugeWide (ht : Print r e ι T ts) (hu : Print r e ι U us)
    (hr : r ≤ 64) (hk : k ≤ 64) (hg : r*n ≤ 2^g)
    (hp : p.length = r) (hi : inspect r n g p ts us = true) (a : Fin n)
    {Z : Mat (Fin r)} (hz : Gauge64 e m Z (environment r n p a)) :
    Gauge64 e (m+1) (Strip.Transfer.shift e T U Z)
      (environment r n (promote r n g p ts us) a) :=
  hz.advance ht.cap hu.cap (ht.move64 hu hr (ht.inspectedWide hu hr hk hg hp hi) a)

end
section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}
variable {w : ℕ} {b : Bool}

theorem Tape64.advanceWide {T U : StripSeq w (Fin r) (n+1)} {σ : Mat (Fin r)}
    {f j : Tag w} (h : Tape64 e b (dropEdge e T) (dropEdge e U) σ p)
    (ht : Labeled64 r ts (T (outEdge e n)) f) (hu : Labeled64 r us (U (outEdge e n)) j)
    (hw : 2^w*2 ≤ 64) (hg : r*4^n ≤ 2^g)
    (hi : approved r n g p (openLetters r e b ts f) (openLetters r e b us j) = true) :
    Tape64 e b T U σ (quartet r n g p (openLetters r e b ts f) (openLetters r e b us j)) := by
  refine ⟨combine_length _ _ _ _, fun x y => ?_⟩
  rw [action_step,quartet,combined _ hg]
  exact (ht.reveal e b _).gaugeWide (hu.reveal e b _) ht.size hw hg h.length (approved.check hi _ _) _
    (h.entry _ _)

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


variable [NeZero w]

variable {s b : Bool} {r g : ℕ} {p : Strip.Lanes.Rows} {ts : Strip.Lanes.Slices}
  {W : Bool → Col w → Mat (Fin r)} {σ : Mat (Fin r)}

theorem last_tapeWide {f : Tag w} {a : Option Axis}
    (h : Tape64 true b (dropEdge true (leftPart W s k))
      (dropEdge true (leftPart W s k)) σ p)
    (h₁ : Labeled64 r ts (W (Strip.shift s k)) (initial w))
    (h₂ : Labeled64 r ts (stamp (tip w b) a (W (Strip.shift s k))) f)
    (hw : 2^w*2 ≤ 64) (hg : r*4^k ≤ 2^g)
    (hi : approved r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f) = true) :
    Tape64 true b (leftPart W s k) (leftHit W s b k a) σ
      (quartet r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f)) := by
  refine Tape64.advanceWide ?_ h₁ ?_ hw hg hi
  · rw [left_plain]; exact h
  · rw [marked_at]; exact h₂

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

variable {w : ℕ} {T U : Col w → Mat (Fin r)} {f j : Tag w} {σ : Mat (Fin r)}

theorem read_physicalWide (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 e σ p) (hw : 2^w*4 ≤ 64) (hi : physicalOK64 r e p ts j = true) :
    Reading64 e 1 (Strip.Transfer.shift e T U σ) (closedStep64 r e p ts j) := by
  have hg : r*1 ≤ 2^6 := by have := ht.size; omega
  exact ⟨((ht.all e).inspectedWide (hu.all e) ht.size hw hg hp.length hi).length,
    (ht.all e).gaugeWide (hu.all e) ht.size hw hg hp.length hi 0 (hp.gauge _)⟩

theorem go_inWide (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 true σ p) (hw : 2^w*4 ≤ 64) (hi : physicalOK64 r true p ts j = true) :
    Reading64 true 1 (send T U σ) (closedStep64 r true p ts j) := read_physicalWide ht hu hp hw hi

theorem go_outWide (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 false σ p) (hw : 2^w*4 ≤ 64) (hi : physicalOK64 r false p ts j = true) :
    Reading64 false 1 (receive T U σ) (closedStep64 r false p ts j) := read_physicalWide ht hu hp hw hi

end

end SquareBand.Film

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}

variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}
  {q : U} {V : Bool → Col w → Bath.Mat d}


open SquareBand.Strip.Transfer SquareBand.Strip.Lanes

variable {r : ℕ} {p : Rows} {ts : Slices} {C : Col w → Bath.Mat (Fin r)}
  {σ : Bath.Mat (Fin r)}

omit [NeZero w] in
theorem go_twiceWide (ht : Labeled64 r ts C (initial w)) (hp : Reading64 true 1 σ p)
    (hw : 2^w*4 ≤ 64) (hi : physicalOK64 r true p ts (initial w) = true) :
    Reading64 true 2 (send C C σ) (closedStep64 r true p ts (initial w)) := by
  have hg : r*1 ≤ 2^6 := by have := ht.size; omega
  exact ⟨((ht.all true).inspectedWide (ht.all true) ht.size hw hg hp.length hi).length,
    (ht.all true).gaugeWide (ht.all true) ht.size hw hg hp.length hi 0 hp.gauge⟩

end Bilayer.Ladder
