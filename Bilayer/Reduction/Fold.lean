module

public import Bilayer.Reduction.Reflection
public import XXZ.DotsFold

/-! Adapt the operator identities in XXZ.DotsFold to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus push push_comp push_id Form Accept bil total total_append total_map total_mul total_add total_eq)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

abbrev Kernel := World → Form Dots.Tile

structure Law (r : Bool) (q : Kernel) : Prop where
  pos : PSD r q
  swap : ∀ (w) {A B}, Accept r A → Accept r B → q w A B = q w B A

structure Preserves (r : Bool) (q : Kernel) (f : Cell → Cell) : Prop where
  sq : Function.Involutive f
  ok : ∀ {A}, Accept r A → Accept r (push f A)
  both : ∀ (w) {A B}, Accept r A → Accept r B → q w (push f A) (push f B) = q w A B

variable {r : Bool} {q : Kernel} {s : ℤ} {A B : Dots.Tile}

theorem push_twice (h : Function.Involutive f) (A : Dots.Tile) :
    push f (push f A) = A := by rw [push_comp,show f ∘ f = id from funext h,push_id]

theorem Preserves.either (h : Preserves r q f) (w) (ha : Accept r A) (hb : Accept r B) :
    q w (push f A) B = q w A (push f B) := by
  simpa only [push_twice h.sq] using h.both w ha (h.ok hb)

def projectQ (q : Kernel) (f : Cell → Cell) (s : ℤ) : Kernel :=
  fun w A B => q w A B + (s:ℝ) * q w A (push f B)

theorem twin_bil (h : Preserves r q f) (hs : s*s = 1)
    (l : List (Dots.Tile × ℤ)) (hl : ∀ a ∈ l, Accept r a.1) (w) :
    bil (Dots.twinList l f s) (Dots.twinList l f s) (q w) =
      2 * bil l l (projectQ q f s w) := by
  simp only [bil,Dots.twinList,total_append,total_map,← total_mul,← total_add]
  apply total_eq
  intro a ha
  apply total_eq
  intro b hb
  have he : (s:ℝ)*s = 1 := by exact_mod_cast hs
  rw [h.either w (hl a ha) (hl b hb),h.both w (hl a ha) (hl b hb)]
  simp only [projectQ,Int.cast_mul]
  linear_combination ((a.2:ℝ) * b.2 * q w a.1 b.1) * he

theorem Law.fold (hq : Law r q) (h : Preserves r q f) (hs : s*s = 1) :
    Law r (projectQ q f s) := by
  constructor
  · intro l hl
    have hot : ∀ a ∈ Dots.twinList l f s, Accept r a.1 := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hl _ ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact h.ok (hl b hb)
    filter_upwards [hq.pos _ hot] with w hw
    rw [twin_bil h hs l hl] at hw
    exact nonneg_of_mul_nonneg_right hw (by norm_num)
  intro w A B ha hb
  rw [projectQ,projectQ,hq.swap w ha hb,hq.swap w ha (h.ok hb),h.either w hb ha]

theorem Preserves.fold {k : Cell → Cell} (h : Preserves r q f) (hk : Preserves r q k)
    (hc : Function.Commute f k) (s) : Preserves r (projectQ q k s) f := by
  refine ⟨h.sq,h.ok,?_⟩
  intro w A B ha hb
  have he : push k (push f B) = push f (push k B) := by
    rw [push_comp,push_comp,show k ∘ f = f ∘ k from (funext hc).symm]
  rw [projectQ,projectQ,h.both w ha hb,he,h.both w ha (hk.ok hb)]

theorem base_law (r) : Law r (base r) :=
  ⟨psd_base r,fun w {_ _} ha hb => base_sym r w ha.1 hb.1⟩

theorem keep (hf : Function.Involutive f) (hm : ∀ w, Motion w f) :
    Preserves false (base false) f :=
  ⟨hf,fun ha => ⟨ha.1.push_ok hf.injective,by simp⟩,
    fun w {_ _} ha hb => (hm w).full_move ha.1 hb.1⟩

end XY.Square.Layers
