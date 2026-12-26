module

public import Bilayer.Ladder.Load
public import Bilayer.Order.Variational

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


open Translation Bilayer.Order

theorem minimum {P : Period} {u : Wave P} (hu : Ground P u) (v : Wave P) :
    (-4 * binding u) * vol P * mass v ≤ 4 * Bilayer.physical 1 P v := by
  have hv := ground_bottom hu v
  rw [residue_self] at hv
  rw [mul_assoc (-4 : ℝ),mul_comm (binding u),binding_eq hu.1,Bilayer.physical]
  linarith

set_option maxHeartbeats 1200000 in
theorem ray {g : ℝ} (hg : 0 ≤ g) (hn : 0 < n) {u : Wave (box n g)}
    (hu : Ground (box n g) u) :
    Rayleigh (periodic isotropic g (side n)) (2 * (-4 * binding u) * (side n:ℝ)^2) := by
  rw [← move_rayleigh (rect (side n) (2*side n))]
  intro f
  obtain ⟨v,hm,he⟩ := realization hg hn (fun x => (f x : ℂ))
  change (XY.ev (fun x => (f x : ℂ)) (emb _ (move (rect (side n) (2*side n)) _))).re = _ at he
  have hv := (real_value f ((Bath.move (rect (side n) (2*side n)))
    (periodic isotropic g (side n)))).symm.trans he
  have hnorm := hm.trans (real_norm f)
  have hp := minimum hu v
  rw [hnorm,vol,card_sites,← hv] at hp
  push_cast at hp
  rw [show 2 * (-4 * binding u) * (side n:ℝ)^2 =
    -4 * binding u * (2 * (side n:ℝ)^2) by ring]
  exact hp

end Bilayer.Ladder
