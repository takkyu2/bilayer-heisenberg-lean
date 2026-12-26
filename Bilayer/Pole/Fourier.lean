module

public import Bilayer.Pole.Strip

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order

variable {n : ℕ} {d : Bool} {a : Vertex n → ℝ} {k : ℕ}
set_option maxHeartbeats 600000

/-- Translation in the cell / checkerboard coordinates, including the
order-two coordinate. -/
def slide (t i : Vertex n) : Vertex n := (i.1-t.1,i.2 ^^ t.2)

theorem slide_inv (i : Vertex n) : Function.Involutive (fun x => slide x i) := by
  intro t
  rcases i with ⟨u,b⟩
  rcases t with ⟨v,c⟩
  cases b <;> cases c <;> simp [slide]

theorem slide_iff (t i j : Vertex n) : t = slide j i ↔ j = slide t i := by
  constructor <;> rintro rfl <;> exact (slide_inv i _).symm

def translate (t : Vertex n) (a : Vertex n → ℝ) (i : Vertex n) := a (slide t i)

theorem translate_strip (ha : InStrip d 0 k a) (t : Vertex n) :
    InStrip d (axis d t) k (translate t a) := by
  intro i hi
  obtain ⟨l,hl,hr,he⟩ := ha (slide t i) hi
  refine ⟨l,hl,hr,?_⟩
  have hs : axis d (slide t i) = axis d i-axis d t := by cases d <;> rfl
  rw [zero_add,hs] at he
  rw [← he,add_sub_cancel]

theorem translated_shadow (d : Bool) (t : Vertex n) (a : Vertex n → ℝ) :
    shadow (cut d (axis d t)) (translate t a) = translate t (shadow (cut d 0) a) := by
  funext i
  have ht : slide t (flipSite (cut d (axis d t)) i) = flipSite (cut d 0) (slide t i) := by
    apply Prod.ext
    · cases d <;> simp [slide,flipSite,flipPoint,cut,axis,turn,Prod.ext_iff] <;> abel
    · cases h : i.2 <;> cases h' : t.2 <;> simp [slide,flipSite,h,h']
  simp only [shadow,translate,ht]

def hat (a : Vertex n → ℝ) (p : Mode n) : ℂ := ∑ x, (a x : ℂ) * basis p x

theorem basis_slide (p t i : Mode n) : basis p (slide t i) = basis p i * conj (basis p t) := by
  have he : tau p.2 (i.2 ^^ t.2) = tau p.2 i.2 * tau p.2 t.2 := by
    cases p.2 <;> cases i.2 <;> cases t.2 <;> norm_num [tau,sublatticeSign]
  simp only [basis,slide,he,charC_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

theorem kernel_val (p i j : Mode n) :
    kernel p i j = (basis p i * conj (basis p j)).re := by
  simp [kernel,ar,ai,Complex.mul_re]

theorem kernel_conv (a : Vertex n → ℝ) (p i j : Mode n) :
    ∑ x, ∑ y, a x * a y * kernel p (slide x i) (slide y j) =
      Complex.normSq (hat a p) * kernel p i j := by
  have hd : ∀ x y, a x * a y * kernel p (slide x i) (slide y j) =
      (basis p i * conj (basis p j) *
        (conj ((a x:ℂ) * basis p x) * ((a y:ℂ) * basis p y))).re := by
    intro x y
    rw [kernel_val,basis_slide,basis_slide,map_mul,starRingEnd_self_apply]
    rw [← Complex.re_ofReal_mul,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
    congr 1
    ring
  simp only [hd,← Complex.re_sum,← mul_sum,← sum_mul,← map_sum]
  rw [← hat,mul_comm (conj _),Complex.mul_conj,kernel_val]
  simp [Complex.mul_re,mul_comm]

theorem corr_orth (a : Vertex n → ℝ) (i j : Mode n) :
    ∑ p, Complex.normSq (hat a p) * kernel p i j =
      (Fintype.card (Mode n) : ℝ) * (∑ t, translate t a i * translate t a j) := by
  simp only [← kernel_conv]
  rw [sum3,mul_sum]
  refine Fintype.sum_equiv (slide_inv i).toPerm _ _ fun x => ?_
  simp only [← mul_sum,kernel,basis_orth,Function.Involutive.coe_toPerm,translate,
    slide_inv i _]
  have h (y : Vertex n) : slide x i = slide y j ↔ y = slide (slide x i) j :=
    slide_iff _ _ _
  simp only [h,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

end Bilayer.Pole
