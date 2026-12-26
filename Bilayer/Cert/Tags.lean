module

public import Bilayer.Cert.Digits

@[expose] public section
noncomputable section

namespace Bilayer.Cert
open Finset


/-! # Arithmetic on checked polynomial evaluations -/

structure Tag where
  val : ℤ
  size : ℤ
  degree : ℕ

def num (z : ℤ) : Tag := ⟨z,z.natAbs,0⟩
def arg (w : ℕ) : Tag := ⟨base w,1,1⟩

instance : Add Tag where
  add a b := ⟨a.val + b.val,a.size+b.size,max a.degree b.degree⟩
instance : Neg Tag where
  neg a := ⟨-a.val,a.size,a.degree⟩
instance : Sub Tag where
  sub a b := ⟨a.val-b.val,a.size+b.size,max a.degree b.degree⟩
instance : Mul Tag where
  mul a b := ⟨a.val*b.val,a.size*b.size,a.degree+b.degree⟩
instance : Pow Tag ℕ where
  pow a n := ⟨a.val^n,a.size^n,a.degree*n⟩

def accepts (w : ℕ) (a : Tag) : Bool :=
  decide (a.size < ((2^w:ℕ):ℤ)) && safe w a.degree a.val

def At (w : ℕ) (x : ℝ) (t : Tag) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (d : I → ℕ),
    (∀ i, d i ≤ t.degree) ∧ (∑ i, |a i|) ≤ t.size ∧
    evalInt a d (base w) = t.val ∧ evalReal a d x = y

variable {w : ℕ} {x y z : ℝ} {a b : Tag}

theorem At.nonneg (h : At w x a y) (hx : 0 ≤ x) (hc : accepts w a) : 0 ≤ y := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨I,inst,c,d,hd,hb,hs,rfl⟩ := h
  exact eval_nonneg (hb.trans_lt hc.1) hd (hs.symm ▸ hc.2) hx

theorem integer (x : ℝ) (w : ℕ) (i : ℤ) : At w x (num i) (i:ℝ) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => 0,?_⟩
  simp [evalInt,evalReal,num]

theorem variableAt (x : ℝ) (w : ℕ) : At w x (arg w) x := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,?_⟩
  simp [evalInt,evalReal,arg]

theorem At.add (h : At w x a y) (k : At w x b z) : At w x (a+b) (y+z) := by
  obtain ⟨I,inst,c,d,hd,hb,hs,rfl⟩ := h
  obtain ⟨J,inst',f,g,hg,hb',hs',rfl⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim c f,Sum.elim d g,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact le_max_of_le_left (hd i)
    · exact le_max_of_le_right (hg j)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]; exact add_le_add hb hb'
  · simp only [evalInt,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact congrArg₂ (· + ·) hs hs'
  simp only [evalReal,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem At.neg (h : At w x a y) : At w x (-a) (-y) := by
  obtain ⟨I,inst,c,d,hd,hb,hs,rfl⟩ := h
  refine ⟨I,inst,fun i => -c i,d,hd,?_,?_,?_⟩
  · simp only [abs_neg]; exact hb
  · change _ = -a.val
    simp only [evalInt,neg_mul,sum_neg_distrib,← hs]
  simp [evalReal]

theorem At.sub (h : At w x a y) (k : At w x b z) : At w x (a-b) (y-z) := by
  rw [sub_eq_add_neg y]
  exact h.add k.neg

theorem At.mul (h : At w x a y) (k : At w x b z) : At w x (a*b) (y*z) := by
  obtain ⟨I,inst,c,d,hd,hb,hs,rfl⟩ := h
  obtain ⟨J,inst',f,g,hg,hb',hs',rfl⟩ := k
  refine ⟨I × J,inferInstance,fun t => c t.1 * f t.2,fun t => d t.1 + g t.2,
    fun t => add_le_add (hd t.1) (hg t.2),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hb hb' (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans hb)
  · change _ = a.val * b.val
    rw [← hs,← hs']
    simp only [evalInt,Fintype.sum_prod_type,pow_add,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [evalReal,Fintype.sum_prod_type,Int.cast_mul,pow_add,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem At.pow (h : At w x a y) (n : ℕ) : At w x (a^n) (y^n) := by
  induction n with
  | zero =>
    have he : a^(0:ℕ) = num 1 := by
      change Tag.mk (a.val^0) (a.size^0) (a.degree * 0) = _
      simp [num]
    rw [he,pow_zero,← Int.cast_one (R:=ℝ)]
    exact integer ..
  | succ n ih =>
    have he : a^(n+1) = a^n * a := by
      change Tag.mk (a.val^(n+1)) (a.size^(n+1)) (a.degree * (n+1)) =
        Tag.mk (a.val^n*a.val) (a.size^n*a.size) (a.degree*n+a.degree)
      simp [pow_succ,Nat.mul_succ]
    rw [he,pow_succ]
    exact ih.mul h

end Bilayer.Cert
