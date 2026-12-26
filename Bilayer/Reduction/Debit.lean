module

public import Bilayer.Reduction.Near
public import Bilayer.Reduction.Contacts
public import XXZ.AtlasDebit

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasDebit. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}
  {F : Dots.Atlas.Family} {p q : Dots.Atlas.Region} {x y : World → ℝ}

theorem front_ok (c e : ℤ) (hn : 0 < n) (h0 : D 0 = 0)
    (h1 : Dots.unpack (D 1) = [(0,step true)]) (w) :
    Amount D n (Dots.Atlas.front c e) w (-(c:ℝ)-(4*e:ℝ)*target w) := by
  let x := ((-c:ℤ):ℝ)*value D w 0 + (e:ℝ)*value D w 1
  refine ⟨fun i => if i = 0 then x else 0,?_,?_⟩
  · rintro (_|i) _
    · exact (Dots.means_mono _ _).add (Dots.means_mono _ _)
    exact Dots.means_blank
  · have hz : value D w 0 = 1 := by
      simp only [value,h0]
      change (ev w.ψ (1 : Op (Bilayer.Pole.Vertex w.L))).re = 1
      rw [ev_one,w.normal,Complex.ofReal_one,Complex.one_re]
    simp only [sum_ite_eq',mem_range,hn,ite_true,x,hz,unit_near h1,Int.cast_neg]
    ring

theorem bill_ok {r : ℕ → ℤ} {f : Dots.Index} (h : Dots.Verified (Dots.Atlas.rates D r f) 0 n) (w : World) :
    ∃ x, Amount D n (Dots.Atlas.bill r) w x ∧ x ≤ Dots.Atlas.sumNat f n := by
  have hr (k) := l1 (Dots.Atlas.page D k) (fun i => r (512*k+i)) 512 w
  choose y hy hz using hr
  refine ⟨_,⟨y,fun k _ => hy k,rfl⟩,?_⟩
  rw [Dots.Atlas.sumNat_eq]
  refine sum_le_sum fun k hk => (hz k).trans ?_
  exact Nat.cast_le.mpr (Nat.ble_eq.mp (h k (Nat.zero_le _) (by simpa using mem_range.mp hk)))

theorem spatial_test {t c e : ℤ} {a b : Dots.Atlas.Pages} {r f}
    (hn : 0 < n) (h0 : D 0 = 0) (h1 : Dots.unpack (D 1) = [(0,step true)])
    (ha : Gives D n a x) {k : ℕ} (hb : Covered D n b k)
    (hr : Dots.Verified (Dots.Atlas.rates D r f) 0 n) (hc : Dots.Verified (Dots.closed ∘ Dots.Atlas.balance t a b c e r) 0 n) :
    ∀ᶠ w in large, (c:ℝ)+4*e*target w-Dots.Atlas.sumNat f n-3*(k:ℝ)*w.g ≤ (t:ℝ)*x w := by
  filter_upwards [ha,hb] with w hw h'
  obtain ⟨y,hy,hy'⟩ := h'
  obtain ⟨z,hz,hz'⟩ := bill_ok hr w
  have hu := ((((hw.mul t).add (hy.mul (-3))).add (front_ok c e hn h0 h1 w)).add hz).done hc
  push_cast at hu
  linarith only [hu,hy',hz']

end XY.Square.Layers.Atlas
