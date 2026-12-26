module

public import Bilayer.Compact.Residual

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # A nearest-neighbour term and a table of additional matchings -/

def pairsAt : ℕ → ℕ → Pairs
  | 0, _ => []
  | k+1, x => (x%4096,x/4096%4096) :: pairsAt k (x/16777216)

def fromCode (x : ℕ) : Row :=
  let a : ℤ := (x/2 % 9223372036854775808 : ℕ)
  (if Nat.beq (x%2) 0 then a else -a,pairsAt (x/18446744073709551616 % 16)
    (x/295147905179352825856))

def bundle (j : ℕ) (v : List ℕ) : Part := ⟨j,v.map fromCode,0⟩

def near (v : List (ℕ × ℕ)) : Parts := v.map fun a => ⟨a.1,[(a.2,[(origin,right)])],0⟩

def input (v : List (ℕ × ℕ)) (V : Parts) := near v ++ V

theorem expand_input (v : List (ℕ × ℕ)) (V : Parts) :
    expand (input v V) = full v (expand V) := by
  rw [input,expand_append,full]
  simp only [expand,near,primary,List.map_map,comp_def,layer,table,castRow,decode,
    List.map_cons,List.map_nil,Prod.map,pt_origin,pt_right]

def leftCost (c : Chart) (D : ℕ) (V : Parts) := size (xP c D V)
def bondCost (c : Chart) (D : ℕ) (V : Parts) := size (zP c D V)

theorem control_input (hs : limited c) (hc : c.Fits n) (hr : Range z t D)
    (v : List (ℕ × ℕ)) (hv : accepted c origin V)
    {a b : ℝ} (ha : cash (leftCost c D V) ≤ a) (hb : cash (bondCost c D V) ≤ b) :
    Control z (rate v t) a b (centre n z t (expand (input v V))) := by
  rw [expand_input]
  rw [leftCost,size_expand] at ha
  rw [bondCost,size_expand] at hb
  have hl : Valid n z t (expand (xP c D V)) := series_valid hr _ _ _ _ _
  have hz : Valid n z t (expand (zP c D V)) := series_valid hr _ _ _ _ _
  have hx := hl.total_le.trans ha
  have hw := hz.total_le.trans hb
  rw [x_eq hs hc hr.pos hv] at hx
  rw [z_eq hs hc hr.pos hv] at hw
  have h := centre_profile hr.pos n (expand V) t
  refine ⟨centre_iso hr.pos t n _,?_⟩
  intro i j hj
  rw [extra n hr.pos]
  refine ⟨?_,(h.2.2 i j hj).le.trans hw⟩
  have h₁ := h.2.1 i
  rw [total_split j,total_split (ex n) (hit 0 _),h.2.2 i j hj] at h₁
  exact (add_right_cancel h₁).le.trans hx

end Bilayer.Triplet.Cluster.Diagram.Compact
