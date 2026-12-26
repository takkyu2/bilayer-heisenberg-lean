module

public import Bilayer.Diagram.Joint

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A finite expression for the whole vacuum polynomial -/

def base (D : ℕ) : Series := [measure D 0 [(1,[(0,east)])]]
def idTerm (D : ℕ) : Series := [measure D 0 [(1,[])]]
def jointSeries (X Y Z : Series) := Z ++ multiply X Y
def factor (D : ℕ) (X Y Z : Series) :=
  idTerm D ++ base D ++ signs X ++ signs Y ++ signs Z ++ multiply X Y
def loss (D : ℕ) (X Y Z : Series) :=
  tally D (traced Z) ++ traced (multiply X Y)
def response (D : ℕ) (X Y Z : Series) : Series :=
  signs (base D) ++ signs (permuted X) ++ signs (permuted Y) ++
  permuted (jointSeries X Y Z) ++ multiply X (permuted X) ++ multiply Y (permuted Y) ++
  signs (multiply (factor D X Y Z) (loss D X Y Z))

variable {n D : ℕ} {c : Chart} {z t : ℝ} {X Y Z : Series}

theorem usable_X (h : Good c 0 east X) : ∀ a ∈ X, usable c a.entries :=
  fun a ha => (good_iff.mp h a ha).1.1
theorem usable_Y (h : Good c east 0 Y) : ∀ a ∈ Y, usable c a.entries :=
  fun a ha => (good_iff.mp h a ha).1.1
theorem usable_Z (h : Good c 0 east X) (k : Good c east 0 Y) (l : Double c Z) :
    ∀ a ∈ jointSeries X Y Z, usable c a.entries := by
  intro a ha
  rcases List.mem_append.mp ha with he | he
  · exact (double_iff.mp l _ he).1.1
  exact (double_iff.mp (double_multiply h k) _ he).1.1

theorem calc_idTerm (n D : ℕ) (z t : ℝ) : calcSum n z t (idTerm D) = 1 := by
  simp [idTerm,calc_cons,val_measure,read_cons,localNet]

theorem calc_base (n D : ℕ) (z t : ℝ) :
    calcSum n z t (base D) = cord z 0 (ex n) := by
  simp [base,calc_cons,val_measure,read_cons,localNet,weave_cons]; rfl

theorem calc_response (hc : c.Fits n) (hz : 0 < z) (t : ℝ) (D : ℕ)
    (h : Good c 0 east X) (k : Good c east 0 Y) (l : Double c Z) :
    calcSum n z t (response D X Y Z) = twice z 0 (ex n)
      (calcSum n z t X) (calcSum n z t Y) (calcSum n z t Z) := by
  simp only [response,calc_append,calc_signs,calc_base,calc_multiply,
    calc_permuted hc hz t (usable_X h),calc_permuted hc hz t (usable_Y k),
    calc_permuted hc hz t (usable_Z h k l),factor,loss,calc_idTerm,calc_tally,
    calc_traced hc hz t l,calc_traced hc hz t (double_multiply h k)]
  simp only [jointSeries,calc_append,calc_multiply,twice,map_add,sub_eq_add_neg]

theorem valid_response (hr : Range z t D) (hc : c.Fits n)
    (h : Good c 0 east X) (k : Good c east 0 Y) (l : Double c Z)
    (hx : Valid n z t X) (hy : Valid n z t Y) (hz : Valid n z t Z) :
    Valid n z t (response D X Y Z) := by
  have hm : Valid n z t (base D) :=
    fun a ha => (List.mem_singleton.mp ha).symm ▸ valid_measure hr _ _ _
  have hi : Valid n z t (idTerm D) :=
    fun a ha => (List.mem_singleton.mp ha).symm ▸ valid_measure hr _ _ _
  have px := hx.permute hc hr.pos (usable_X h)
  have py := hy.permute hc hr.pos (usable_Y k)
  have xy := hx.multiply' hy
  have pz := (hz.append xy).permute hc hr.pos (usable_Z h k l)
  have hf : Valid n z t (factor D X Y Z) :=
    (((((hi.append hm).append hx.signs').append hy.signs').append hz.signs').append xy)
  have ht : Valid n z t (loss D X Y Z) :=
    (valid_tally hr n _).append (valid_trace_mul hr hc h k hx hy)
  exact ((((((hm.signs'.append px.signs').append py.signs').append pz).append
    (hx.multiply' px)).append (hy.multiply' py)).append (hf.multiply' ht).signs')

end Bilayer.Triplet.Cluster.Diagram
