module

public import Bilayer.Six.Stars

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

def network (g : ℝ) (a b c : Addr) (K : Addr → Addr → ℝ) :=
  fan g a (K a) +
  fan g b (fun y => if a=b ∨ a=y then 0 else K b y) +
  fan g c (fun y => if (a=c ∨ a=y) ∨ (b=c ∨ b=y) then 0 else K c y)

theorem stars_view (hn : 12 < side n) (hg : 0 ≤ g) (p : Pose n)
    (ha : Close 5 a) (hb : Close 5 b) (hc : Close 5 c)
    (K : Site (box n g) → Site (box n g) → ℝ) :
    stars (view p a) (view p b) (view p c) K =
      network g a b c (fun x y => K (view p x) (view p y)) := by
  simp only [stars,network,from_view hn hg]
  have ha' := ha.near (by decide)
  have hb' := hb.near (by decide)
  have hc' := hc.near (by decide)
  have hi {A B : Prop} {dA : Decidable A} {dB : Decidable B} {t : ℝ} (h : A ↔ B) :
      @ite ℝ A dA 0 t = @ite ℝ B dB 0 t := by
    exact @if_congr _ _ _ dA dB _ _ _ _ h rfl rfl
  have eq {x y : Addr} (hx : Near x) (hy : Near y) :
      (view p x : Site (box n g)) = view p y ↔ x = y := view_inj hn p hx hy
  congr 1
  · congr 1
    apply fan_congr hb
    intro y hy
    apply hi
    exact (or_congr (eq ha' hb') (eq ha' hy))
  · apply fan_congr hc
    intro y hy
    apply hi
    exact (or_congr (or_congr (eq ha' hc') (eq ha' hy))
      (or_congr (eq hb' hc') (eq hb' hy)))

theorem network_mean (a b c : Addr) (K : Pose n → Addr → Addr → ℝ) :
    (𝔼 p, network g a b c (K p)) = network g a b c (fun x y => 𝔼 p, K p x y) := by
  simp only [network,expect_add_distrib]
  rw [expect_fan a (fun p => K p a),
    expect_fan b (fun p y => if a=b ∨ a=y then 0 else K p b y),
    expect_fan c (fun p y => if (a=c ∨ a=y) ∨ (b=c ∨ b=y) then 0 else K p c y)]
  congr 1
  · congr 1
    apply congrArg (fan g b)
    funext y
    split <;> simp_all
  · apply congrArg (fan g c)
    funext y
    split <;> simp_all

def localSwitch (u : Wave (box n g)) (r s : Arm) (p : Pose n) (x y : Addr) :=
  switch u (view p r.c) (view p r.a) (view p r.b) (view p s.c)
    (view p s.a) (view p s.b) (view p x) (view p y)

theorem network_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (r s : Arm) (ha : Close 5 s.a) (hb : Close 5 s.b) (hc : Close 5 s.c) :
    network g s.c s.a s.b (fun x y => 𝔼 p, localSwitch u r s p x y) =
      𝔼 p, 6 * prodR (r.spin u p) (L u (s.spin u p)) := by
  obtain ⟨z,hz,hv⟩ := alignment hg hu
  rw [← network_mean _ _ _ (localSwitch u r s)]
  refine expect_congr rfl fun p _ => ?_
  change _ = 6 * prodR (weighted u (view p r.c) (view p r.a) (view p r.b))
    (L u (weighted u (view p s.c) (view p s.a) (view p s.b)))
  erw [energy_stars hz hu hv,stars_view hn hg p hc ha hb]
  rfl

end Bilayer.Dynamic.Six
