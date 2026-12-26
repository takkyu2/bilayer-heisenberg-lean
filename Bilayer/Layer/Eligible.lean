module

public import Bilayer.Layer.Chain
public import Bilayer.Signal.Bound

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY (Op adOp ev)
open scoped Matrix.Norms.L2Operator

theorem ev_le (hu : mass u = 1) (A : Op (Vertex n)) :
    |(ev (changeBasis g u) A).re| ≤ ‖A‖ := by
  have hp := XY.Square.Pulse.val_norm (changeBasis g u) A
  have hn := XY.Square.Pulse.val_norm (changeBasis g u) (-A)
  rw [XY.Square.Pulse.val,XY.ev_neg,Complex.neg_re,norm_neg,norm_eq u,hu,mul_one] at hn
  rw [XY.Square.Pulse.val,norm_eq u,hu,mul_one] at hp
  exact abs_le.mpr ⟨neg_le.mp hn,hp⟩

theorem product_data (hu : Ground (box n g) u) (i j : Vertex n) (a b : ℕ) :
    (ev (changeBasis g u) ((nested u (pulse i) a)ᴴ * nested u (pulse j) b)).re =
    4 * data u i j (a+b) := by
  have he : ev (changeBasis g u) ((nested u (pulse i) a)ᴴ * nested u (pulse j) b) =
      ev (changeBasis g u) (((Pole.shifted u)^a * Pole.field (pulse i))ᴴ *
        ((Pole.shifted u)^b * Pole.field (pulse j))) := by
    rw [nested,nested,apply_both,apply_both,XY.iter_action (shifted_kernel hu),
      XY.iter_action (shifted_kernel hu),Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rw [he,Matrix.conjTranspose_mul,field_adj,((shifted_hermitian u).pow a).eq,mul_assoc,
    ← mul_assoc ((Pole.shifted u)^a),← pow_add,pulse_readout hu.1]

theorem data_le (hg : g ≤ 4) (hu : Ground (box n g) u) (i j : Vertex n) (a b : ℕ) :
    |data u i j (a+b)| ≤ XY.Square.Bands.cost a * XY.Square.Bands.cost b := by
  have h := (ev_le hu.1 _).trans (((packed u hg i a).adj.mul (packed u hg j b)).le)
  rw [product_data hu,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
  linarith only [h]

theorem eligible (hg : g ≤ 4) (hu : Ground (box n g) u) : Eligible (input u) := by
  intro z a b
  have hs : |phase z| = 1 := by unfold phase sublatticeSign; split <;> norm_num
  rw [input,abs_mul,hs,one_mul,around]
  exact Signal.mean_abs fun p => data_le hg hu _ _ a b

end Bilayer.Layer
