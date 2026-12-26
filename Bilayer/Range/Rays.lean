module

public import Bilayer.Range.Ink

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep


/-! # Integer weights per site after eliminating its unobserved sign -/

def baseDen (z : ℕ → ℕ) (v : Pin × ℕ) : ℤ := if v.2 = 8 then 1 else (weights z v.2).d

def rawRay (z : ℕ → ℕ) (l : List Pin) (m : ℕ) (v : Pin × ℕ) : Ink :=
  if v.2 = 8 then Ink.real 1 else
    let w := weights z v.2
    if v.1 ∈ l then ⟨w.c, if m.testBit v.1.val then -w.s else w.s⟩
    else Ink.real w.d

variable {z : ℕ → ℕ}

theorem rawRay_spec (hz : z 8 = 0) (l : List Pin) (m : ℕ) (v : Pin × ℕ) :
    (rawRay z l m v).cast = (baseDen z v:ℂ) * ray z l m false v := by
  obtain ⟨_,he,hf⟩ := weights_valid z v.2
  have h₁ := congrArg Complex.ofReal he
  have h₂ := congrArg Complex.ofReal hf
  simp only [Complex.ofReal_mul,Complex.ofReal_intCast] at h₁ h₂
  by_cases h₀ : v.2 = 8
  · simp [rawRay,h₀,baseDen,ray,off z hz,Ink.cast_real]
  by_cases hi : v.1 ∈ l
  · cases h : m.testBit v.1.val <;>
      simp [rawRay,h₀,hi,h,Ink.cast,baseDen,ray,doubled,pm,← h₁,← h₂] <;> ring
  simp [rawRay,h₀,baseDen,hi,Ink.cast_real,ray]

theorem ray_conj (z : ℕ → ℕ) (l : List Pin) (m : ℕ) (v : Pin × ℕ) :
    ray z l m true v = conj (ray z l m false v) := by
  by_cases hi : v.1 ∈ l
  · cases h : m.testBit v.1.val <;> simp [ray,hi,h,doubled,pm]
  simp [ray,hi]

def Port.denom (z : ℕ → ℕ) (o : Port) := (o.rays.map (baseDen z)).prod

def Port.raw (o : Port) (z : ℕ → ℕ) (l : List Pin) (m : ℕ) : Ink :=
  Ink.all (rawRay z l m) o.rays

theorem Port.denom_pos (z : ℕ → ℕ) (o : Port) : 0 < Port.denom z o := by
  apply Ink.prod_pos
  intro i
  unfold baseDen
  split
  · exact one_pos
  exact (weights_valid z i.2).1

theorem Port.raw_spec (hz : z 8 = 0) (l : List Pin) (m : ℕ) (o : Port) :
    (o.raw z l m).cast = (Port.denom z o:ℂ) * o.shape z l m false :=
  Ink.all_spec _ (rawRay_spec hz l m)

theorem Port.reverse (z : ℕ → ℕ) (l : List Pin) (m : ℕ) (o : Port) :
    o.shape z l m true = conj (o.shape z l m false) := by
  simp only [shape,map_list_prod,List.map_map,Function.comp_def]
  apply congrArg List.prod
  exact List.map_congr_left fun i _ => ray_conj z l m i

def project (b u : Bool) (w : Ink) : Ink :=
  if u then (if b then ⟨-w.i,0⟩ else ⟨0,w.i⟩) else Ink.real w.r

theorem project_spec (b u : Bool) (w : Ink) :
    (project b u w).cast =
      (signPart (!b) u false * w.cast + signPart (!b) u true * conj w.cast) / 2 := by
  cases b <;> cases u <;> simp [Ink.cast,project,Ink.real,signPart,phase,pm] <;>
    ring_nf; simp [Complex.I_sq]

def outInt (z : ℕ → ℕ) (b : Bool) (l t : List Pin) (y m : ℕ) (o : Port) : Ink :=
  if present o.pin t then Ink.real (Port.denom z o) else
    project b (tagged o.pin y) (o.raw z l m)

theorem outInt_spec (hz : z 8 = 0) (b : Bool) (l t : List Pin) (y m : ℕ) (o : Port) :
    (outInt z b l t y m o).cast = (Port.denom z o : ℂ) * outside z b l t y m o := by
  rw [outInt,outside]
  split
  · simp [Ink.cast_real]
  rw [project_spec,Port.raw_spec hz,o.reverse z l m,map_mul,map_intCast]
  ring

end Bilayer.Range
