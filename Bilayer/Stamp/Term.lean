module

public import Bilayer.Stamp.Net

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R}

theorem net_charge (h : Domain s z t) (j : ℕ) (e : Row) :
    t^j * total ((e.1:ℂ) • net α z e.2) ≤ cash (Weighted.charge s j e) := by
  have h₀ := h.nonneg
  have h₁ := h.denom
  have h₂ := total_weave h.pos (α) (Compact.decode e.2)
  rw [h.val,show (Compact.decode e.2).length = e.2.length by simp [Compact.decode]] at h₂
  rw [net,total_smul,Complex.norm_intCast]
  have hu := unit_pos
  have hp := h.qpos
  have hr := safe_div (e.1.natAbs * s.P^e.2.length * s.N^j * unit) (s.D^j * s.Q^e.2.length)
    (by push_cast; positivity)
  push_cast only [Nat.cast_mul,Nat.cast_pow] at hr
  calc
    _ ≤ s.limit^j * ((e.1.natAbs:ℝ) * s.share^e.2.length) := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      gcongr
      · exact mul_nonneg (abs_nonneg _) (total_nonneg _)
      · exact pow_nonneg (h₀.trans h.le) _
      · exact h.le
    _ = ((e.1.natAbs:ℝ) * s.P^e.2.length * s.N^j * unit / ((s.D:ℝ)^j * s.Q^e.2.length)) / unit := by
      unfold Units.limit Units.share
      rw [div_pow,div_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hr hu.le

def joinedAt (α : Cell → R) (z : ℝ) : Term → Poly R
  | .one r => (r.1:ℂ) • net α z r.2
  | .four f a b c => (z:ℂ)^4 • joined (α <| pt f.a) (α <| pt f.b) (α <| pt f.c) (α <| pt f.d) a b c

theorem pair_val (i j k l : ℕ) (x : ℤ) :
    (x:ℂ) • net α z [(i,j),(k,l)] =
    (z:ℂ)^4 • ((x:ℂ) • two (α <| pt i) (α <| pt j) (α <| pt k) (α <| pt l)) := by
  change (x:ℂ) • (cord z (α <| pt i) (α <| pt j) * (cord z (α <| pt k) (α <| pt l) * 1)) = _
  simp only [two,cord,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  ring

theorem pick_eval (i j k l : ℕ) (x : ℤ) :
    joinedAt α z (pick i j k l x) = (x:ℂ) • net α z [(i,j),(k,l)] := by
  rw [pair_val,pick]
  split
  · simp [joinedAt,joined]
  split <;> simp [joinedAt,joined]

theorem parse_eval (r : Row) : joinedAt α z (parse r) = (r.1:ℂ) • net α z r.2 := by
  rcases r with ⟨x,_|⟨⟨i,j⟩,_|⟨⟨k,l⟩,_|_⟩⟩⟩
  · rfl
  · rfl
  · exact pick_eval i j k l x
  · rfl

theorem fee_bound (α : Cell → R) (h : Domain s z t) (j : ℕ) (e : Term) :
    t^j * total (joinedAt α z e) ≤ cash (Term.fee s j e) := by
  cases e with
  | one r => exact net_charge h j r
  | four f a b c =>
    have ht := h.nonneg
    have h₀ := h.denom
    have hp := h.qpos
    have hu := unit_pos
    let p := Overlap.price a b c
    have hr := safe_div (p * s.P^2 * s.N^j * unit) (s.D^j * s.Q^2)
      (by push_cast; positivity)
    push_cast only [Nat.cast_mul,Nat.cast_pow] at hr
    have hs := scaled_le (α <| pt f.a) (α <| pt f.b) (α <| pt f.c) (α <| pt f.d) z (Overlap.price_le a b c)
    rw [h.val] at hs
    have hx := mul_le_mul (pow_le_pow_left₀ ht h.le j) hs (total_nonneg _)
      (pow_nonneg (ht.trans h.le) _)
    refine hx.trans ?_
    have he : s.limit^j * ((p:ℝ) * s.share^2) =
        ((p:ℝ)*s.P^2*s.N^j*unit / ((s.D:ℝ)^j*s.Q^2)) / unit := by
      unfold Units.limit Units.share
      rw [div_pow,div_pow]
      field_simp
    exact he.le.trans (div_le_div_of_nonneg_right hr hu.le)

end Bilayer.Triplet.Cluster.Stamp
