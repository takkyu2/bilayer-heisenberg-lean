module

public import Bilayer.Order.Star
public import Bilayer.Drive

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)


/-! # Gaussian and energy estimates for a real mode -/

def field (a : Site P → ℝ) (e : Link P) := a (src e) + a (dst e)
def lap (a : Site P → ℝ) (i : Site P) := ∑ d, P.w d * (a i + a (nbr i d))
def wave (a : Site P → ℝ) (u : Wave P) := diagonalSpin (mode a) u

theorem integration_by_parts (a f : Site P → ℝ) :
    (∑ e : Link P, P.w e.2 * (field a e * field f e)) = ∑ i, lap a i * f i := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_bool,lap,sum_mul,← sum_add_distrib]
  rw [sum_comm (f:=fun r d => P.w d * (a (r,true) + a (nbr (r,true) d)) * f (r,true) +
    P.w d * (a (r,false) + a (nbr (r,false) d)) * f (r,false))]
  refine sum_congr rfl fun d _ => ?_
  let t := q P (step P d)
  simp only [field,src,dst,nbr,incident,Bool.false_eq_true,ite_true,ite_false]
  have h : (∑ r, P.w d * (a (r,true) + a (r+t,false)) * f (r,true)) =
      ∑ r, P.w d * (a (r-t,true) + a (r,false)) * f (r-t,true) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun r => by simp)
  rw [sum_add_distrib,h,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold t
  ring

theorem drives_lap (a : Site P → ℝ) :
    Drives P (field a) (lap a) := by
  intro v
  rw [mode_prod,RP.work,← integration_by_parts]
  rfl

theorem lap_cost (a : Site P → ℝ) {w : ℝ} (ha : ∀ i, lap a i = w * a i) :
    RP.price (P:=P) (field a) = w * (∑ i, a i ^ 2) / 2 := by
  change (∑ e : Link P, P.w e.2 * ((field a e)^2 / 2)) = _
  simp only [← mul_div_assoc,← sum_div,sq,integration_by_parts,ha,mul_assoc,← mul_sum]

theorem probed (a : Site (box n g) → ℝ) {w : ℝ} (ha : ∀ i, lap a i = w * a i)
    {u : Wave (box n g)} (hu : Ground (box n g) u) (t : ℝ) :
    t * (w * mass (wave a u)) ≤ E u (wave a u) + t^2 * (w * (∑ i, a i ^ 2) / 2) := by
  have he : wave (lap a) u = (w:ℂ) • wave a u := by
    funext σ
    simp only [wave,diagonalSpin,mode,ha,mul_assoc,← mul_sum,Complex.ofReal_mul,
      Pi.smul_apply,smul_eq_mul]
  have h := susceptibility hu (drives_lap a) (wave a u) t
  rw [← show wave (lap a) u = diagonalSpin (mode (lap a)) u from rfl,he,scale_left,
    prodR_self,lap_cost a ha] at h
  exact h

theorem exchange_spin (u : Wave P) (i j : Site P) :
    (∑ σ, (spin (σ i) - spin (σ j))^2 / 4 * dotRe (u σ) (u (σ ∘ Equiv.swap i j))) =
      swapCost u i j - mass u / 2 - 2 * C u i j := by
  rw [C_eq,swapCost,mass]
  simp only [sum_div,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ i = σ j
  · rw [show σ ∘ Equiv.swap i j = σ from funext (Equiv.apply_swap_eq_self h),
      h,self_dot,spin_sq]
    ring
  revert h
  cases σ i <;> cases σ j <;> norm_num [spin,dotRe] <;> ring

theorem exchange_mode (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (a : Site (box n g) → ℝ) {i j : Site (box n g)} (h : i ≠ j) :
    (∑ σ, -(mode a σ - mode a (σ ∘ Equiv.swap i j))^2 / 4 *
      dotRe (u σ) (u (σ ∘ Equiv.swap i j))) = -4 * C u i j * (a i - a j)^2 := by
  have hh := exchange_spin u i j
  rw [hu.1,(isotropy hg hu h).2] at hh
  simp only [mode_swap _ _ h,mul_pow,← neg_mul,mul_div_assoc,mul_assoc,← mul_sum]
  rw [hh]
  ring

theorem energy_rule (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (a : Site (box n g) → ℝ) :
    E u (wave a u) = ∑ e : Link (box n g), (box n g).w e.2 *
      (-4 * C u (src e) (dst e) * (a (src e) - a (dst e))^2) := by
  rw [E,prodR,L,wave,diagonal_sum_rule hu,Fintype.sum_prod_type]
  exact sum_congr rfl fun r _ => sum_congr rfl fun d _ =>
    congrArg ((box n g).w d * ·) (exchange_mode hg hu a (across (r,d) (r,d)))

end Bilayer.Order
