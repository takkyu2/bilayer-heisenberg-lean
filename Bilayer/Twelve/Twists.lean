module

public import Bilayer.Twelve.Bits

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A path from an arbitrary balanced word to a representative -/

def applyA (m : ℕ) :=
  bitSwap 3 11 (bitSwap 2 10 (bitSwap 1 9 (bitSwap 0 8 m)))

def applyB (m : ℕ) :=
  bitSwap 9 10 (bitSwap 8 11 (bitSwap 5 6 (bitSwap 4 7 (bitSwap 1 2 (bitSwap 0 3 m)))))

def applyD (m : ℕ) :=
  bitSwap 10 11 (bitSwap 8 9 (bitSwap 6 7 (bitSwap 4 5 (bitSwap 2 3 (bitSwap 0 1 m)))))
def applyC (m : ℕ) := m ^^^ 4095

theorem applyA_eq (m : ℕ) : bits (applyA m) = A (bits m) := by
  have e : ∀ i : Pin,
      Equiv.swap (0:Pin) 8 (Equiv.swap (1:Pin) 9 (Equiv.swap (2:Pin) 10 (Equiv.swap (3:Pin) 11 i))) = exchangeA i := by
    decide +kernel
  simp only [applyA,bitSwap_eq]
  exact funext fun i => congrArg (bits m) (e i)

theorem applyB_eq (m : ℕ) : bits (applyB m) = B (bits m) := by
  have e : ∀ i : Pin,
      Equiv.swap (0:Pin) 3 (Equiv.swap (1:Pin) 2 (Equiv.swap (4:Pin) 7 (Equiv.swap (5:Pin) 6 (Equiv.swap (8:Pin) 11 (Equiv.swap (9:Pin) 10 i))))) = exchangeB i := by
    decide +kernel
  simp only [applyB,bitSwap_eq]
  exact funext fun i => congrArg (bits m) (e i)

theorem applyD_eq (m : ℕ) : bits (applyD m) = D (bits m) := by
  have e : ∀ i : Pin,
      Equiv.swap (0:Pin) 1 (Equiv.swap (2:Pin) 3 (Equiv.swap (4:Pin) 5 (Equiv.swap (6:Pin) 7 (Equiv.swap (8:Pin) 9 (Equiv.swap (10:Pin) 11 i))))) = exchangeD i := by
    decide +kernel
  simp only [applyD,bitSwap_eq]
  exact funext fun i => congrArg (bits m) (e i)

theorem applyC_eq (m : ℕ) : bits (applyC m) = complement (bits m) := by
  have h : ∀ i : Pin, (4095:ℕ).testBit i = true := by decide +kernel
  ext i
  simp [applyC,bits,complement,Nat.testBit_xor,h]

def travel3 (t m : ℕ) : ℕ :=
  let x := if t.testBit 0 then applyA m else m
  let y := if t.testBit 1 then applyB x else x
  if t.testBit 2 then applyC y else y

def travel (d : Color) (t m : ℕ) : ℕ :=
  let x := travel3 t m
  if d.2.2.2.isSome && t.testBit 3 then applyD x else x

def sign3 (d : Color) (t : ℕ) :=
  ((d.1 && t.testBit 0) ^^ (d.2.1 && t.testBit 1)) ^^ (d.2.2.1 && t.testBit 2)

def reverseSign (d : Color) (t : ℕ) :=
  (d.2.2.2.getD false && t.testBit 3) ^^ sign3 d t

theorem sign_xor (a b : Bool) : wSign (a ^^ b) = wSign a * wSign b := by
  cases a <;> cases b <;> simp [wSign]

theorem move3 {v : Bits → ℝ} {d : Color} (h : HasColor d v) (t m : ℕ) :
    v (bits (travel3 t m)) = wSign (sign3 d t) * v (bits m) := by
  rcases h with ⟨_,a,b,c,_⟩
  cases ha : t.testBit 0 <;> cases hb : t.testBit 1 <;> cases hc : t.testBit 2 <;>
    simp [travel3,sign3,ha,hb,hc,applyA_eq,applyB_eq,applyC_eq,a _,b _,c _,
      sign_xor,show wSign false = 1 from rfl] <;> ring

theorem move_word {v : Bits → ℝ} {d : Color} (h : HasColor d v) (t m : ℕ) :
    v (bits (travel d t m)) = wSign (reverseSign d t) * v (bits m) := by
  have h₀ := move3 h t m
  cases hd : d.2.2.2 with
  | none => simpa [travel,reverseSign,hd] using h₀
  | some b =>
    have hb := h.2.2.2.2 b hd
    cases ht : t.testBit 3 <;>
      simp [travel,reverseSign,hd,ht,applyD_eq,hb _,h₀,sign_xor,mul_assoc]

end Bilayer.Block.Twelve
