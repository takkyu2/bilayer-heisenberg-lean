module

public import Bilayer.Range.Run

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

variable {a : Atlas} {z : ℕ → ℕ} {H : Plate} {o : Cells P} {l : List Step}

/-! # Splitting the calculation into independently checked groups of paths -/

abbrev Code := List (ℕ × ℕ)
structure Path where
  x : ℕ
  y : ℕ
  neg : Bool
  code : Code
  deriving DecidableEq

def follow : List Step → ℕ → ℕ → Bool → Code → List Path
  | [],x,y,n,C => [⟨x,y,n,C⟩]
  | e::t,x,y,n,C =>
    let o := y &&& bit e.i != 0
    if ((x &&& bit e.i != 0) ^^ (x &&& bit e.j != 0)) ^^ o then
      follow t x y n ((e.key,1)::C) ++
      follow t (x ^^^ bit e.i) (y ^^^ bit e.i ^^^ bit e.j) (n ^^ o) ((e.key,2)::C)
    else follow t x y n ((e.key,0)::C)

def paths (b : Bool) :=
  follow (outer b) 3 0 false [] ++ follow (outer b) 0 3 true [] ++ follow (outer b) 3 3 true []

def scaleOf (z : ℕ → ℕ) : Code → ℤ
  | [] => 1
  | (k,d)::C =>
    let p := weights z k
    (if d == 0 then p.d else if d == 1 then p.c else p.s) * scaleOf z C

def pay (z : ℕ → ℕ) (H : Plate) (p : Path) : ℤ :=
  (if p.neg then -scaleOf z p.code else scaleOf z p.code) * pulseVal z H p.x p.y

def total (z : ℕ → ℕ) (H : Plate) (s : List Path) := (s.map (pay z H)).sum

theorem sum_follow (z : ℕ → ℕ) (H : Plate) (l : List Step) (x y : ℕ) (n : Bool) (C : Code) :
    total z H (follow l x y n C) =
      (if n then -scaleOf z C else scaleOf z C) * run z H l x y := by
  induction l generalizing x y n C with
  | nil => simp [total,pay,follow,run]
  | cons e t ih =>
    rw [follow,run]
    split
    · rw [show ∀ s t, total z H (s ++ t) = total z H s + total z H t by
          intros; simp [total],ih,ih]
      cases n <;> cases he : (y &&& bit e.i != 0) <;> simp [scaleOf] <;> ring
    rw [ih]
    cases n <;> simp [scaleOf] <;> ring

theorem sum_paths (z : ℕ → ℕ) (b : Bool) :
    total z (plate b) (paths b) = valueInt z b := by
  have h (s t) : total z (plate b) (s ++ t) = total z (plate b) s + total z (plate b) t := by
    simp [total]
  simp only [paths,h,sum_follow,scaleOf,valueInt]
  simp
  ring

end Bilayer.Range
