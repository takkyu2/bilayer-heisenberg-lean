module

public import XXZ.FilmReading

/-! Wider virtual bonds for the two-leg trial state. Adapted from
XXZ.FilmGauge, FilmTags, FilmLabel, FilmPass, FilmTape, FilmSeed,
FilmSides, FilmCross, FilmPermute and FilmReading, see docs/Sources.md.

The copy of the rounding estimate is necessary because 64² / 2^84
exceeds 10^(-22). We propagate 3 / 10^22 per transfer. The final
10^(-18) bound still holds for four steps on either side.
The closed transfer and the direct panel both use six address bits. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film
open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer SquareBand.Strip.Lanes

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


def fee64 (n : ℕ) : ℝ := (2^n-1)*3/10^22

structure Gauge64 (e : Bool) (n : ℕ) (X Y : Mat d) : Prop where
  norm : size e X (2^n)
  err : size e (Y-X) (fee64 n)

omit [DecidableEq d] in
theorem Gauge64.zero {e : Bool} {X : Mat d} (h : size e X 1) : Gauge64 e 0 X X := by
  exact ⟨by simpa using h,by simpa [fee64] using size.zero (d := d) e⟩

omit [DecidableEq X] [DecidableEq d] in
theorem Gauge64.advance {e : Bool} {Y Z W : Mat d} {T U : X → Mat d} (h : Gauge64 e n Y Z)
    (ht : Capacity T 2) (hu : Capacity U 2)
    (he : size e (W - Strip.Transfer.shift e T U Z) (3/10^22)) :
    Gauge64 e (n+1) (Strip.Transfer.shift e T U Y) W := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  refine ⟨by simpa only [pow_succ'] using h.norm.shift h2 ht hu,?_⟩
  convert h.err.update h2 ht hu he using 1
  unfold fee64
  ring

omit [DecidableEq d] in
theorem Gauge64.pair {A B C D : Mat d} (hn : n ≤ 4) (hm : m ≤ 4)
    (h : Gauge64 true n A B) (g : Gauge64 false m C D) :
    |Strip.Transfer.inner B D - Strip.Transfer.inner A C| ≤ 1/10^18 := by
  have hs (k : ℕ) (hk : k ≤ 4) : (2:ℝ)^k ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
  have hf (k : ℕ) (hk : k ≤ 4) : fee64 k ≤ 1/10^20 := by
    unfold fee64
    linarith only [hs k hk]
  have H : Prices (B-A) (1/10^20) := Prices.mono h.err (hf n hn)
  have G : Tests (D-C) (1/10^20) := Tests.mono g.err (hf m hm)
  have HA : Prices A 16 := Prices.mono h.norm (hs n hn)
  have HD : Tests D 17 := by
    have hu := G.add (Tests.mono g.norm (hs m hm))
    rw [sub_add_cancel] at hu
    exact hu.mono (by norm_num)
  have he : Strip.Transfer.inner B D - Strip.Transfer.inner A C =
      Strip.Transfer.inner (B-A) D + Strip.Transfer.inner A (D-C) := by
    simp only [Strip.Transfer.inner,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
    ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (H.2 _ _ HD) (HA.2 _ _ G)).trans (by norm_num))

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

theorem symbol_width64 {x : Rows} (hr : r ≤ 64) (hx : x.length = r) (e : Bool) :
    (symbol r 52 x e).length = r := by
  cases e
  · simp only [symbol,Bool.false_eq_true,ite_false]
    exact hx
  simp only [symbol,ite_true]
  exact turnRows_length hx (by omega : r ≤ 2^7) _

theorem turn_column64 {x : Rows} (hr : r ≤ 64) (hx : x.length = r) (e : Bool)
    (A : Slices) (i : Fin k) (he : A[i.val]?.getD [] = symbol r 52 x e) :
    turn e (symbolMap r k A) i = ((2:ℝ)^50)⁻¹ • Strip.overReal (matrix r r 52 x) := by
  apply turn_general e A i ((2:ℝ)^50) 52 (matrix r r 52 x)
  rw [atSlice,he,symbol_matrix hx (by omega : r ≤ 120)]

omit [Fintype X] [DecidableEq X] in
theorem symbols_width64 (hr : r ≤ 64) (hc : checkedSign r ts = true) (e : Bool)
    (ι : X ≃ Fin k) (s : X → Bool × ℕ) (hs : ∀ x, (s x).2 < ts.length) :
    ∀ t ∈ symbols r e ts ι s, t.length = r := by
  intro t hmem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hmem
  exact symbol_width64 hr (read_word hc (hs (ι.symm j))).1 e

omit [DecidableEq X] in
theorem print_words64 (hr : r ≤ 64) (hc : checkedSign r ts = true) (e : Bool)
    (ι : X ≃ Fin k) {T : X → Mat (Fin r)} (h : Capacity T 2)
    (s : X → Bool × ℕ) (hs : ∀ x, (s x).2 < ts.length) (ht : ∀ x, T x = marked r ts (s x)) :
    Print r e ι T (symbols r e ts ι s) := by
  refine ⟨h,List.length_ofFn,symbols_width64 hr hc e ι s hs,?_⟩
  funext x
  have hw := read_word hc (hs x)
  exact (ht x).trans (hw.2.symm.trans (turn_column64 hr hw.1 e _ (ι x) (symbols_at ι s x)).symm)

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}
variable {w : ℕ}

structure Labeled64 (r : ℕ) (ts : Slices) (T : Col w → Mat (Fin r)) (f : Tag w) : Prop where
  checked : checkedSign r ts = true
  size : r ≤ 64
  cap : Capacity T 2
  bound : ∀ c, (f c).2 < ts.length
  value : ∀ c, T c = marked r ts (f c)

variable {T : Col w → Mat (Fin r)} {f : Tag w}

theorem labeled64 (hr : r ≤ 64) (hc : checkedSign r ts = true)
    (hl : ts.length = 2^w*4) (h : Capacity (tensor w r ts) 2) :
    Labeled64 r ts (tensor w r ts) (initial w) := by
  refine ⟨hc,hr,h,fun c => hl.symm ▸ (columnCode w c).isLt,fun c => ?_⟩
  norm_num [initial,marked,tensor,Strip.column]

theorem Labeled64.hit (h : Labeled64 r ts T f) (a : Axis) (i : Fin w) :
    Labeled64 r ts (Film.hit a i T) (toggle a i f) := by
  refine ⟨h.checked,h.size,cap_hit h.cap a i,fun c => h.bound (alter a i c),fun c => ?_⟩
  rw [Film.hit,h.value]
  simp only [marked,signAt,toggle]
  by_cases hx : negative a (c.1 i) = true <;> by_cases hy : (f (alter a i c)).1 = true <;>
    simp [hx,hy]

theorem Labeled64.all (h : Labeled64 r ts T f) (e : Bool) :
    Print r e (columnCode w) T (allLetters r e ts f) :=
  print_words64 h.size h.checked e _ h.cap f h.bound h.value

theorem Labeled64.reveal (h : Labeled64 r ts T f) (e b x : Bool) :
    Print r e (hiddenCode w) (shown b x T) (openLetters r e b ts f x) :=
  print_words64 h.size h.checked e _ (cap_shown h.cap b x) (f ∘ peek b x)
    (fun _ => h.bound _) (fun _ => h.value _)

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

variable {ι : X ≃ Fin k} {T U : X → Mat (Fin r)}

omit [DecidableEq X] in
theorem Print.inspected64 (ht : Print r e ι T ts) (hu : Print r e ι U us) (hr : r ≤ 64)
    (hk : k ≤ 16) (hg : r*n ≤ 2^g) (hp : p.length = r) (hi : inspect r n g p ts us = true) :
    Pass r n k p ts us (promote r n g p ts us) :=
  secondPass hk (by omega) hg ht.length hu.length hu.width
    (fronts_mid (by omega) hg hp ht.width) hi rfl

omit [DecidableEq X] in
theorem Print.move64 (ht : Print r e ι T ts) (hu : Print r e ι U us) (hr : r ≤ 64)
    (h : Pass r n k p ts us q) (a : Fin n) :
    size e (environment r n q a -
      Strip.Transfer.shift e T U (environment r n p a)) (3/10^22) := by
  rw [ht.eq,hu.eq,shift_rename]
  have hb : (r : ℝ) ≤ 64 := by exact_mod_cast hr
  cases e
  · exact (h.right a).mono (by unfold stepError; linarith only [hb])
  · have hh := pow_le_pow_left₀ (by positivity) hb 2
    exact (h.left a).mono (by unfold stepError; linarith only [hh])

omit [DecidableEq X] in
theorem Print.gauge64 (ht : Print r e ι T ts) (hu : Print r e ι U us)
    (hr : r ≤ 64) (hk : k ≤ 16) (hg : r*n ≤ 2^g)
    (hp : p.length = r) (hi : inspect r n g p ts us = true) (a : Fin n)
    {Z : Mat (Fin r)} (hz : Gauge64 e m Z (environment r n p a)) :
    Gauge64 e (m+1) (Strip.Transfer.shift e T U Z)
      (environment r n (promote r n g p ts us) a) :=
  hz.advance ht.cap hu.cap (ht.move64 hu hr (ht.inspected64 hu hr hk hg hp hi) a)

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}
variable {w : ℕ} {b : Bool}

structure Tape64 (e b : Bool) (T U : StripSeq w (Fin r) n) (σ : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  entry : ∀ x y, Gauge64 e n (action e b T U σ x y) (environment r (4^n) p (serial e x y))

structure Seed64 (e : Bool) (σ : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  size : size e σ 1
  value : ∀ i : Fin 1, environment r 1 p i = σ

theorem Seed64.gauge {σ : Mat (Fin r)} (h : Seed64 e σ p) (i : Fin 1) :
    Gauge64 e 0 σ (environment r 1 p i) := by
  rw [h.value]
  exact Gauge64.zero h.size

theorem Tape64.zero {T U : StripSeq w (Fin r) 0} {σ : Mat (Fin r)} (h : Seed64 e σ p) :
    Tape64 e b T U σ p := by
  refine ⟨h.length, fun x y => ?_⟩
  rw [action_zero]
  exact h.gauge _

theorem Tape64.advance {T U : StripSeq w (Fin r) (n+1)} {σ : Mat (Fin r)}
    {f j : Tag w} (h : Tape64 e b (dropEdge e T) (dropEdge e U) σ p)
    (ht : Labeled64 r ts (T (outEdge e n)) f) (hu : Labeled64 r us (U (outEdge e n)) j)
    (hw : 2^w*2 ≤ 16) (hg : r*4^n ≤ 2^g)
    (hi : approved r n g p (openLetters r e b ts f) (openLetters r e b us j) = true) :
    Tape64 e b T U σ (quartet r n g p (openLetters r e b ts f) (openLetters r e b us j)) := by
  refine ⟨combine_length _ _ _ _, fun x y => ?_⟩
  rw [action_step,quartet,combined _ hg]
  exact (ht.reveal e b _).gauge64 (hu.reveal e b _) ht.size hw hg h.length (approved.check hi _ _) _
    (h.entry _ _)

theorem Tape64.close {T U : StripSeq w (Fin r) (n+m)} {σ : Mat (Fin r)}
    (h : Tape64 true b (beginWith n m T) (beginWith n m U) σ p)
    (j : Tape64 false b (endWith n m T) (endWith n m U) 1 q)
    (hn : n ≤ 4) (hm : m ≤ 4) (x y : Row n) (u v : Row m) :
    |Strip.Transfer.inner (environment r (4^n) p (serial true x y))
        (environment r (4^m) q (serial false u v)) -
        picture b T U σ (Fin.append x u) (Fin.append y v)| ≤ 1/10^18 := by
  rw [picture_parts]
  exact Gauge64.pair hn hm (h.entry x y) (j.entry u v)

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

theorem seed_in64 (h : Strip.Test.level r ((2^30)^2) p = true) :
    Seed64 true (diagonal (Strip.prob r (↑((2^30)^2:ℕ)) p)) (inlet r p) := by
  have hp (i : Fin r) : i.val < p.length := (Strip.Test.level_eq h).1.symm ▸ i.isLt
  have hb (i : Fin r) : (p.map (· <<< 24))[i.val]?.getD 0 < offset 96 := by
    have hh := Strip.Test.level_bound h i
    simp [hp,offset,Nat.shiftLeft_eq] at hh ⊢
    omega
  refine ⟨by simp [inlet,diagonalInput],Prices.diag (fun i => by unfold Strip.prob; positivity)
    (Strip.Test.level_unit (by decide) h),fun a => ?_⟩
  rw [environment,lone,inlet,diagonal_entry (by decide) hb]
  ext i j
  by_cases he : i = j
  · subst j
    norm_num [Strip.overReal,weights,Strip.prob,hp,Nat.shiftLeft_eq]
    ring
  simp [Strip.overReal,weights,he]

theorem seed_out64 (r : ℕ) : Seed64 false (1 : Mat (Fin r)) (outlet r) := by
  have hb (i : Fin r) : (List.replicate r (1 <<< 84 : ℕ))[i.val]?.getD 0 < offset 96 := by
    simp [offset]
  refine ⟨by simp [outlet,diagonalInput],Tests.eye,fun a => ?_⟩
  rw [environment,lone,outlet,diagonal_entry (by decide) hb]
  ext i j
  by_cases he : i = j
  · subst j
    norm_num [Strip.overReal,weights,Nat.shiftLeft_eq]
  simp [Strip.overReal,weights,he]

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


variable [NeZero w]

variable {s b : Bool} {r g : ℕ} {p : Strip.Lanes.Rows} {ts : Strip.Lanes.Slices}
  {W : Bool → Col w → Mat (Fin r)} {σ : Mat (Fin r)}

theorem last_tape64 {f : Tag w} {a : Option Axis}
    (h : Tape64 true b (dropEdge true (leftPart W s k))
      (dropEdge true (leftPart W s k)) σ p)
    (h₁ : Labeled64 r ts (W (Strip.shift s k)) (initial w))
    (h₂ : Labeled64 r ts (stamp (tip w b) a (W (Strip.shift s k))) f)
    (hw : 2^w*2 ≤ 16) (hg : r*4^k ≤ 2^g)
    (hi : approved r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f) = true) :
    Tape64 true b (leftPart W s k) (leftHit W s b k a) σ
      (quartet r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f)) := by
  refine Tape64.advance ?_ h₁ ?_ hw hg hi
  · rw [left_plain]; exact h
  · rw [marked_at]; exact h₂

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


def direct64 (r n : ℕ) (p : Rows) :=
  (List.range n).map fun i => sections 96 r (panel 96 n r 6 i p)

def contract64 (r n m : ℕ) (p q : Rows) :=
  product 96 96 208 m 6 (direct64 r n p) (indirect r m q)

theorem direct_entry64 (hp : p.length = r) (hr : r ≤ 64) (x : Fin n) (i j : Fin r) :
    matrix n (r*r) 96 (direct64 r n p) x (address i j) = plane r n 96 p x i j := by
  have hi : x.val < (List.range n).length := by simp
  simp only [matrix,Matrix.of_apply,Strip.Lanes.val,direct64,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getElem_range]
  exact panel_value hp (show r ≤ 2^6 by omega) x.isLt i.isLt j.isLt 96

theorem contract_eq64 (hr : r ≤ 64) (hm : m ≤ 64) (_hp : p.length = r) (hq : q.length = r) :
    matrix n m 208 (contract64 r n m p q) =
      matrix n (r*r) 96 (direct64 r n p) * matrix (r*r) m 96 (indirect r m q) := by
  have hh := Nat.mul_le_mul hr hr
  have hb : (↑(r*r:ℕ):ℤ) ≤ 4096 := by omega
  exact (fast_matrix (by decide : 0 < 96) (by decide : 0 < 96) (by decide : 96 ≤ 208)
    (show m ≤ 2^6 from hm) (by simp [direct64] : (direct64 r n p).length = n) (indirect_length hq m)
    (by omega) (by norm_num [offset]; omega) rfl rfl).2

theorem contract_read64 (hr : r ≤ 64) (hm : m ≤ 64) (hp : p.length = r) (hq : q.length = r)
    (x : Fin n) (y : Fin m) :
    Strip.Transfer.inner (environment r n p x) (environment r m q y) =
      (matrix n m 208 (contract64 r n m p q) x y : ℝ) / 2^168 := by
  rw [inner_eq,contract_eq64 hr hm hp hq,Matrix.mul_apply,
    ← Equiv.sum_comp (finProdFinEquiv (m:=r) (n:=r)),Fintype.sum_prod_type]
  simp only [Int.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : finProdFinEquiv (i,j) = address i j := by
    apply Fin.ext
    change j.val+r*i.val=i.val*r+j.val
    ring
  rw [he,direct_entry64 hp hr,indirect_entry hq]
  simp only [environment,Matrix.smul_apply,Strip.overReal,Matrix.of_apply,smul_eq_mul,Int.cast_mul]
  ring

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}

def contractRow64 (r k : ℕ) (p q : Rows) :=
  permute k (contract64 r (4^(k+1)) (4^k) p q)

theorem decoded_value64 (hr : r ≤ 64) (hk : k ≤ 3) (hp : p.length = r) (hq : q.length = r)
    (x y : Row (k+1)) (u v : Row k) :
    decoded k (contractRow64 r k p q) (Fin.append x u) (Fin.append y v) =
      Strip.Transfer.inner (environment r (4^(k+1)) p (serial true x y))
        (environment r (4^k) q (serial false u v)) := by
  rw [contract_read64 hr (show 4^k ≤ 64 from Nat.pow_le_pow_right (by decide) hk) hp hq]
  let z := contract64 r (4^(k+1)) (4^k) p q
  change (Strip.Lanes.val 208 (permute k z) (boundaryCode k (Fin.append x u))
    (boundaryCode k (Fin.append y v)) : ℝ) / 2^168 = _
  rw [permute_val k z (boundaryCode k (Fin.append x u)) (boundaryCode k (Fin.append y v)),
    locate_val]
  rfl

theorem Tape64.accurate {w : ℕ} [NeZero w] {W : Bool → Col w → Mat (Fin r)}
    {ρ : Bool → Mat (Fin r)} {s b : Bool} {a : Option Axis} {zs : Rows}
    (h : Tape64 true b (leftPart W s k) (leftHit W s b k a) (ρ s) p)
    (j : Tape64 false b (rightPart W s k) (rightPart W s k) 1 q)
    (hr : r ≤ 64) (hk : k ≤ 3) (hz : contractRow64 r k p q = zs) :
    Accurate k zs (viewMat W ρ s b (centerBit k) a) := by
  subst zs
  refine ⟨permute_length _ _,fun x y => ?_⟩
  obtain ⟨⟨x,u⟩,rfl⟩ := (Fin.appendEquiv (k+1) k).surjective x
  obtain ⟨⟨y,v⟩,rfl⟩ := (Fin.appendEquiv (k+1) k).surjective y
  have hj : Tape64 false b (endWith (k+1) k (route W s (k+1+k)))
      (endWith (k+1) k (puncture W s b k a)) 1 q := by
    rw [right_plain]; exact j
  change |decoded k _ (Fin.append x u) (Fin.append y v) - _| ≤ _
  rw [decoded_value64 hr hk h.length j.length]
  exact Tape64.close (T := route W s (k+1+k)) (U := puncture W s b k a)
    h hj (by omega) (by omega) x y u v

end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


structure Reading64 (e : Bool) (n : ℕ) (Y : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  gauge : Gauge64 e n Y (environment r 1 p 0)

def price64 (r : ℕ) (p q : Rows) := matrix 1 1 208 (contract64 r 1 1 p q) 0 0

theorem Seed64.read {Z : Mat (Fin r)} (h : Seed64 e Z p) : Reading64 e 0 Z p :=
  ⟨h.length,h.gauge _⟩

theorem Reading64.bound {Y Z : Mat (Fin r)} {i : ℤ} {c : ℝ}
    (h : Reading64 true n Y p) (j : Reading64 false m Z q) (hn : n ≤ 4) (hm : m ≤ 4)
    (hr : r ≤ 64) (he : price64 r p q = i) (hc : c ≤ (i : ℝ)/2^168 - 1/10^18) :
    c ≤ Strip.Transfer.inner Y Z := by
  have hu := Gauge64.pair hn hm h.gauge j.gauge
  have hx : Strip.Transfer.inner (environment r 1 p 0) (environment r 1 q 0) =
      (i:ℝ) / 2^168 :=
    (contract_read64 hr (by decide : 1 ≤ 64) h.length j.length 0 0).trans
      (congrArg (fun z : ℤ => (z:ℝ)/2^168) he)
  rw [hx,abs_le] at hu
  exact hc.trans (sub_le_comm.mp hu.2)

variable {w : ℕ} {T U : Col w → Mat (Fin r)} {f j : Tag w} {σ : Mat (Fin r)}

def closedStep64 (r : ℕ) (e : Bool) (p : Rows) (ts : Slices) (j : Tag w) :=
  promote r 1 6 p (allLetters r e ts (initial w)) (allLetters r e ts j)

def physicalOK64 (r : ℕ) (e : Bool) (p : Rows) (ts : Slices) (j : Tag w) :=
  inspect r 1 6 p (allLetters r e ts (initial w)) (allLetters r e ts j)

theorem read_physical64 (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 e σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK64 r e p ts j = true) :
    Reading64 e 1 (Strip.Transfer.shift e T U σ) (closedStep64 r e p ts j) := by
  have hg : r*1 ≤ 2^6 := by have := ht.size; omega
  exact ⟨((ht.all e).inspected64 (hu.all e) ht.size hw hg hp.length hi).length,
    (ht.all e).gauge64 (hu.all e) ht.size hw hg hp.length hi 0 (hp.gauge _)⟩

theorem go_in64 (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 true σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK64 r true p ts j = true) :
    Reading64 true 1 (send T U σ) (closedStep64 r true p ts j) := read_physical64 ht hu hp hw hi

theorem go_out64 (ht : Labeled64 r ts T (initial w)) (hu : Labeled64 r ts U j)
    (hp : Seed64 false σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK64 r false p ts j = true) :
    Reading64 false 1 (receive T U σ) (closedStep64 r false p ts j) := read_physical64 ht hu hp hw hi

end

end SquareBand.Film
