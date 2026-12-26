module

public import Bilayer.Block.Bits

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A path from an arbitrary balanced word to a representative -/

def applyA (m : ℕ) :=
  bitSwap 8 9 (bitSwap 6 7 (bitSwap 4 5 (bitSwap 2 3 (bitSwap 0 1 m))))

def applyB (m : ℕ) := bitSwap 7 9 (bitSwap 6 8 m)
def applyC (m : ℕ) := m ^^^ 1023

theorem applyA_eq (m : ℕ) : bits (applyA m) = A (bits m) := by
  have e : ∀ i : Pin,
      Equiv.swap (0:Pin) 1 (Equiv.swap 2 3 (Equiv.swap 4 5
        (Equiv.swap 6 7 (Equiv.swap 8 9 i)))) = exchangeA i := by decide +kernel
  simp only [applyA,bitSwap_eq]
  exact funext fun i => congrArg (bits m) (e i)

theorem applyB_eq (m : ℕ) : bits (applyB m) = B (bits m) := by
  have e : ∀ i : Pin, Equiv.swap (6:Pin) 8 (Equiv.swap 7 9 i) = exchangeB i := by decide +kernel
  simp only [applyB,bitSwap_eq]
  exact funext fun i => congrArg (bits m) (e i)

theorem applyC_eq (m : ℕ) : bits (applyC m) = complement (bits m) := by
  have h : ∀ i : Pin, (1023:ℕ).testBit i = true := by decide +kernel
  ext i
  simp [applyC,bits,complement,Nat.testBit_xor,h]

def travel (t m : ℕ) : ℕ :=
  let x := if t.testBit 0 then applyA m else m
  let y := if t.testBit 1 then applyB x else x
  if t.testBit 2 then applyC y else y

def reverseSign (d : Color) (t : ℕ) :=
  ((d.1 && t.testBit 0) ^^ (d.2.1 && t.testBit 1)) ^^ (d.2.2 && t.testBit 2)

theorem sign_xor (a b : Bool) : wSign (a ^^ b) = wSign a * wSign b := by
  cases a <;> cases b <;> simp [wSign]

theorem move_word {v : Bits → ℝ} {d : Color} (h : HasColor d v) (t m : ℕ) :
    v (bits (travel t m)) = wSign (reverseSign d t) * v (bits m) := by
  rcases h with ⟨_,a,b,c⟩
  cases ha : t.testBit 0 <;> cases hb : t.testBit 1 <;> cases hc : t.testBit 2 <;>
    simp [travel,reverseSign,ha,hb,hc,applyA_eq,applyB_eq,applyC_eq,a _,b _,c _,
      sign_xor,show wSign false = 1 from rfl] <;> ring

end Bilayer.Block
