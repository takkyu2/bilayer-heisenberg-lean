module

public import Bilayer.Duplex.VerticalEnergy
public import Bilayer.Iris.Mix.Codes
public import Bilayer.Reduction.Patch

/-! Reindexing the single-sheet blocks inside the mixed dictionary. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000


open Dots (Index Report)
open Dots.Atlas (Pages page)
open Dots.Atlas.Singlet (codes pageCount)

theorem in_plane (x : ℕ) : Mix.codes (101888+x) = mark false (codes x) := by
  have h : Nat.ble 101888 (101888+x) = true := Nat.ble_eq.mpr (by omega)
  rw [Mix.codes,h]
  simp [mark]

theorem bottom_moment (w : World) (z : Dots.Match) :
    moment w (Dots.carry (includeCell false) z) = Layers.moment w z := by
  simp [moment,chain,Dots.carry,List.map_map,includeCell,link,point,
    Function.comp_def,Layers.moment,Layers.chain,Layers.link,Layers.point]

theorem plane_values (k : ℕ) (w : World) :
    value (page Mix.codes (199+k)) w = Layers.value (page codes k) w := by
  ext i
  rw [value,page,show 512*(199+k)+i = 101888+(512*k+i) by ring,in_plane,read_mark,bottom_moment]
  rfl

def liftPlane (p : Pages) : Pages := fun k =>
  if k < 199 then Dots.blank else p (k-199)

theorem plane_amount {w : World} {p : Pages} {z}
    (h : Layers.Atlas.Amount codes pageCount p w z) :
    Amount Mix.codes 512 (liftPlane p) w z := by
  obtain ⟨f,hf,hz⟩ := h
  refine ⟨fun k => if k < 199 then 0 else f (k-199),?_,?_⟩
  · intro k hk
    by_cases he : k < 199
    · simp only [he,ite_true,liftPlane]
      exact Dots.means_blank
    simp only [he,ite_false,liftPlane]
    have hw := plane_values (k-199) w
    rw [Nat.add_sub_of_le (by omega : 199 ≤ k)] at hw
    rw [hw]
    exact hf _ (by unfold pageCount; omega)
  · rw [show 512 = 199+pageCount from rfl,sum_range_add]
    have he : (∑ k ∈ range 199, if k < 199 then (0:ℝ) else f (k-199)) = 0 :=
      sum_eq_zero fun k hk => ite_eq_left (mem_range.mp hk)
    rw [he,zero_add]
    simpa using hz

theorem plane_profits {p : Pages} (h : Layers.Atlas.Profits codes pageCount p) :
    Profits Mix.codes 512 (liftPlane p) := by
  filter_upwards [h] with w hw
  obtain ⟨x,hx,h'⟩ := hw
  exact ⟨x,plane_amount hx,h'⟩

def slot (k i : ℕ) (c : ℤ) : Pages :=
  fun j => if j = k then Dots.monomial i c else Dots.blank

theorem slot_ok {k n} (hk : k < n) (D i c w) :
    Amount D n (slot k i c) w ((c:ℝ)*value (page D k) w i) := by
  refine ⟨fun j => if j = k then (c:ℝ)*value (page D k) w i else 0,?_,?_⟩
  · intro j _
    by_cases h : j = k
    · subst j
      simp only [slot,ite_true]
      exact Dots.means_mono _ _
    simp only [slot,h,ite_false]
    exact Dots.means_blank
  · simp [sum_ite_eq',hk]

theorem page_zero (D : Index) : page D 0 = D := by
  funext i
  simp [page]

theorem main_values (w) : value (page Mix.codes 199) w = Layers.value codes w := by
  have hp := plane_values 0 w
  rw [page_zero] at hp
  exact hp

theorem constant_ok (w) : value (page Mix.codes 199) w 0 = 1 := by
  rw [main_values]
  have h : codes 0 = 0 := by decide +kernel
  rw [Layers.value,h]
  change (ev w.ψ (1 : Op (Vertex w.L))).re = 1
  rw [ev_one,w.normal,Complex.ofReal_one,Complex.one_re]

theorem lateral_ok (w) : value (page Mix.codes 199) w 1 = -4 * target w := by
  rw [main_values]
  exact unit_near (D:=codes) (by decide +kernel) w

theorem vertical_ok (w) :
    value (page Mix.codes 0) w 0 = -12 * Bilayer.Order.rungC w.u := by
  have h : readPairs (Mix.codes 0) = [(join 0 false,join 0 true)] := by decide +kernel
  rw [← vertical_eq]
  change moment w (readPairs (Mix.codes 0)) = _
  rw [h]
  simp [moment,chain,verticalCost]

end XY.Square.Layers.Both.Atlas
