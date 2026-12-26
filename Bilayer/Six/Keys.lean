module

public import Bilayer.Six.Label

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

def k1 (a b c d e f : Addr) := lower (basic a b c d e f) (basic a b c d f e)

theorem read_k1 (u : Wave (box n g)) (a b c d e f : Addr) :
    read u (k1 a b c d e f) = T u a b c d e f :=
  read_lower (read_basic ..) ((read_basic ..).trans (T_last ..))

def k2 (a b c d e f : Addr) := lower (k1 a b c d e f) (k1 a b d c e f)

theorem read_k2 (u : Wave (box n g)) (a b c d e f : Addr) :
    read u (k2 a b c d e f) = T u a b c d e f :=
  read_lower (read_k1 ..) ((read_k1 ..).trans (T_middle ..))

def k3 (a b c d e f : Addr) := lower (k2 a b c d e f) (k2 b a c d e f)

theorem read_k3 (u : Wave (box n g)) (a b c d e f : Addr) :
    read u (k3 a b c d e f) = T u a b c d e f :=
  read_lower (read_k2 ..) ((read_k2 ..).trans (T_first ..))

def k4 (a b c d e f : Addr) := lower (k3 a b c d e f) (k3 e f c d a b)

theorem read_k4 (u : Wave (box n g)) (a b c d e f : Addr) :
    read u (k4 a b c d e f) = T u a b c d e f :=
  read_lower (read_k3 ..) ((read_k3 ..).trans (T_reverse ..))

/-- The endpoint flips, reversal, and three choices of the middle pair
exhaust the orderings of three disjoint bonds. -/
def key (a b c d e f : Addr) :=
  lower (k4 a b c d e f) (lower (k4 a b e f c d) (k4 e f a b c d))

theorem read_key (hn : 12 < side n) (ha : Near a) (hb : Near b)
    (hc : Near c) (hd : Near d) (he : Near e) (hf : Near f)
    (hnodup : [a,b,c,d,e,f].Nodup) (u : Wave (box n g)) :
    read u (key a b c d e f) = T u a b c d e f := by
  have h₁ : [c,d,e,f].Nodup := hnodup.tail.tail
  have h₂ : [a,b,c,d].Nodup := by
    simp at hnodup ⊢
    tauto
  exact read_lower (read_k4 ..) (read_lower
    ((read_k4 ..).trans (T_exchange hn hc hd he hf h₁ u a b).symm)
    ((read_k4 ..).trans ((T_exchange hn ha hb hc hd h₂ _ _ _).trans (T_reverse ..))))

end Bilayer.Dynamic.Six
