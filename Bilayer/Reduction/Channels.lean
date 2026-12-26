module

public import Bilayer.Reduction.Items
public import XXZ.AtlasChannels

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasChannels. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

def entryTerm (c : Dots.Atlas.Channel) (w : World) (a b : Dots.Atlas.Node) :=
  (c.copies:ℝ) * weighted c.format c.depth c.mode w (a.part c) (b.part c)

variable {F : Dots.Atlas.Family} {p q : Dots.Atlas.Region}

def bond (F : Dots.Atlas.Family) (w : World) (a b : Dots.Atlas.Node) := Dots.total F fun c => entryTerm c w a b

def blockForm (F : Dots.Atlas.Family) (w : World) (p q : Dots.Atlas.Region) :=
  Dots.total p fun a => Dots.total q fun b => bond F w a b

theorem bond_symm (hf : Dots.Atlas.Certified F) (ha : Dots.Atlas.Good F p) (hb : Dots.Atlas.Good F q)
    {a b} (h₁ : a ∈ p) (h₂ : b ∈ q) (w) : bond F w a b = bond F w b a := by
  apply Dots.total_eq
  intro c hc
  rw [entryTerm,entryTerm,swap (hf c hc) (ha c hc a h₁) (hb c hc b h₂)]

theorem blocks_pos (hf : Dots.Atlas.Certified F) (hp : Dots.Atlas.Good F p) :
    ∀ᶠ w in large, 0 ≤ blockForm F w p p := by
  induction F with
  | nil => exact Eventually.of_forall fun w => by simp [blockForm,bond,Dots.total]
  | cons c f ih =>
    have hv : Dots.Atlas.Legal c.mode (p.map (fun a => a.part c)) := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact hp _ List.mem_cons_self _ hu
    have ht := ih (fun d hd => hf d (List.mem_cons_of_mem _ hd))
      (fun d hd => hp d (List.mem_cons_of_mem _ hd))
    filter_upwards [gram_positive (hf c List.mem_cons_self) hv,ht] with w ha hb
    have h := add_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.copies) ha) hb
    simpa only [blockForm,bond,rect,Dots.total_map,Dots.total_cons,entryTerm,Dots.total_add,Dots.total_mul] using h

theorem coefficients_ok (a b : Dots.Atlas.Node) (hb : ∀ c ∈ F, Dots.Atlas.Valid c.mode (b.part c)) (w) :
    Dots.Atlas.onImages (fun i => full w (Dots.tile a.site) (Dots.tile i)) b.images (Dots.Atlas.coefficients a b F) =
      bond F w a b := by
  induction F with
  | nil => simp [Dots.Atlas.onImages,Dots.val,Dots.Atlas.coefficients,bond]
  | cons c f ih =>
    rw [Dots.Atlas.coefficients,Dots.Atlas.adjust_ok,ih (fun d hd => hb d (List.mem_cons_of_mem c hd))]
    rw [bond,bond,Dots.total_cons,entryTerm,weighted,orbit_form,← (hb c List.mem_cons_self).2]
    simp only [Dots.Atlas.Channel.weight,show ∀ x y : ℤ, Int.mul x y = x*y from fun _ _ => rfl,
      Dots.Atlas.Node.part,Dots.Atlas.Item.info,Dots.Atlas.onImages,Dots.val,Dots.total_map,Int.cast_mul,Int.cast_natCast]
    ring

end XY.Square.Layers.Atlas
