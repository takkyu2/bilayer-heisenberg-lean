module

public import Bilayer.Twelve.Tolerance

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A scalar arithmetic test for positivity of one projected block -/

variable {r : ℕ}

def eyeCode (r : ℕ) := stripe r (fun i j => if i = j then 1 else 0)
def sheetCode (r : ℕ) := stripe r (fun _ _ => 1)

theorem eye_pack (r : ℕ) : pack (eye r) = eyeCode r :=
  stripe_pack _ (fun i j => by simp [eye,Fin.val_inj])

theorem sheet_pack (r : ℕ) : pack (sheet r) = sheetCode r :=
  stripe_pack _ (fun _ _ => rfl)

def tiny (r : ℕ) (e c z : ℤ) :=
  (decide ((r:ℤ) * r * (|e| * 1 + c) < ↑(2^(lane-1):ℕ))) &&
  Cert.safe (lane-1) (r*r) (e * sheetCode r - z) &&
  Cert.safe (lane-1) (r*r) (e * sheetCode r + z)

theorem tiny_ok {M : Table r} {c e : ℤ} (h : Small M c) (ht : tiny r e c (pack M)) :
    Small M e := by
  simp only [tiny,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h₁ : Cert.safe (lane-1) (r*r) (pack (e • sheet r - M)) := by
    rw [pack_sub,pack_mul,sheet_pack]
    exact ht.1.2
  have h₂ : Cert.safe (lane-1) (r*r) (pack (e • sheet r - -M)) := by
    rw [sub_neg_eq_add,pack_add,pack_mul,sheet_pack]
    exact ht.2
  have hn : Small (-M) c := fun i j => by simpa using h i j
  intro i j
  have hu := pack_nonneg (((sheet_small r).smul e).sub h) ht.1.1 h₁ i j
  have hl := pack_nonneg (((sheet_small r).smul e).sub hn) ht.1.1 h₂ i j
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,sheet,smul_eq_mul,mul_one] at hu hl
  rw [abs_le]; omega

structure Factor where
  scale : ℤ
  rim : ℤ
  rows : List ℕ

def test (r : ℕ) (a z : ℤ) (t : Factor) :=
  let s := t.scale
  let e := t.rim
  (decide (0 < s)) && (fmt r).ready 8 &&
    tiny r e (|s| * a + r * (2^40:ℤ)^2 + |(r:ℤ)*e| * 1)
      (s*z - stripe r (rawDot r t.rows) - ((r:ℤ)*e) * eyeCode r)

theorem test_ok {M : Table r} {a : ℤ} {t : Factor} (h : Small M a)
    (ht : test r a (pack M) t) (v : Fin r → ℝ) : 0 ≤ evalQ M v := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  apply error_transfer (e:=t.rim) ht.1.1 (gram_nonneg ht.1.2 t.rows) _ v
  apply tiny_ok (((h.smul t.scale).sub (gram_small ht.1.2 _)).sub ((eye_small r).smul _))
  rw [pack_sub,pack_sub,pack_mul,pack_mul,gram_pack,eye_pack]
  exact ht.2

theorem certified {p : Route} {W : List Mask4} {X : List ℕ} {c : List ℤ} {t : Factor}
    (hp : p.ready) (hw : verifyImages p W X)
    (ht : test p.size (Route.cost (mix W c)) (weightedImage p.size X c) t) :
    AtColor (mix W c) p.color := by
  rw [← image_rule hw] at ht
  exact Route.to_color hp (test_ok (p.small_block _) ht)

end Bilayer.Block.Twelve
