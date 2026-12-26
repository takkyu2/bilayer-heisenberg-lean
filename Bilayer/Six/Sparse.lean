module

public import Bilayer.Six.Locality

@[expose] public section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

def separated (r s : Arm) (x y : Addr) : Bool :=
  (r.a == r.b || r.c != r.a && r.c != r.b) &&
    ((s.a == s.b || s.c != s.a && s.c != s.b) &&
    (((r.c != s.c && (r.c != s.a && r.c != s.b)) &&
      ((r.a != s.c && (r.a != s.a && r.a != s.b)) && (r.b != s.c && (r.b != s.a && r.b != s.b)))) &&
    ((r.c != x && r.c != y) && ((r.a != x && r.a != y) && (r.b != x && r.b != y)))))

theorem vanishes (hn : 12 < side n) (u : Wave (box n g))
    {r s : Arm} (hr : fits r) (hs : fits s) {x y : Addr} (hx : Near x) (hy : Near y)
    (h : separated r s x y) (p : Pose n) : localSwitch u r s p x y = 0 := by
  obtain ⟨ha,hb,hc⟩ := sites hr
  obtain ⟨hd,he,hf⟩ := sites hs
  simp only [separated,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  have eq {a b : Addr} (ha : Near a) (hb : Near b) :
      @Eq (Site (box n g)) (view p a) (view p b) ↔ a = b := view_inj hn p ha hb
  apply switch_vanish
  · simpa only [simple,Ne,eq ha hb,eq hc ha,
      eq hc hb] using h.1
  · simpa only [simple,Ne,eq hd he,eq hf hd,
      eq hf he] using h.2.1
  · simpa only [apart,Ne,eq hc hf,eq hc hd,eq hc he,
      eq ha hf,eq ha hd,eq ha he,
      eq hb hf,eq hb hd,eq hb he] using h.2.2.1
  simpa only [misses,Ne,eq hc hx,eq hc hy,
    eq ha hx,eq ha hy,eq hb hx,
    eq hb hy] using h.2.2.2

def sparseSwitch (r s : Arm) (x y : Addr) : Lin :=
  if separated r s x y then [] else switchRow r s x y

theorem sparse_switch_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {r s : Arm} (hr : fits r) (hs : fits s) {x y : Addr} (hx : Near x) (hy : Near y) :
    val u (sparseSwitch r s x y) = 2 * 𝔼 p, localSwitch u r s p x y := by
  unfold sparseSwitch
  split
  · rename_i h
    simp [vanishes hn u hr hs hx hy h]
  exact switch_row_val hn hg hu hr hs hx hy

def localRow (r s : Arm) := stencil s.c s.a s.b (sparseSwitch r s)

theorem local_row_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {r s : Arm} (hr : fits r) (hs : central s) :
    val u (localRow r s) = 2 * price u r s := by
  obtain ⟨ha,hb,hc⟩ := centers hs
  rw [localRow,stencil_val,price,← network_double]
  exact network_congr hc ha hb fun x y hx hy =>
    sparse_switch_val hn hg hu hr (fits_of_central hs) hx hy

def sparseEnergy (A B : List Arm) : Lin :=
  A.flatMap fun r => B.flatMap fun s => times r (times s (localRow r s))

variable {A B : List Arm}

theorem sparse_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : core A) (hb : core B) : val u (sparseEnergy A B) = 2 * total g (price u) A B := by
  have h (r : Arm) (hr : central r) :
      val u (B.flatMap fun s => times r (times s (localRow r s))) =
        2 * (B.map fun s => r.weight g * (s.weight g * price u r s)).sum := by
    induction B with
    | nil => simp
    | cons s B ih =>
      simp only [core,List.all_cons,Bool.and_eq_true] at hb
      rw [List.flatMap_cons,val_append,val_times,val_times,ih hb.2,List.map_cons,List.sum_cons,
        local_row_val hn hg hu (fits_of_central hr) hb.1]
      ring
  induction A with
  | nil => simp [sparseEnergy,total]
  | cons r A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    rw [sparseEnergy,List.flatMap_cons,val_append,h r ha.1,← sparseEnergy,ih ha.2,
      total,total,List.map_cons,List.sum_cons,mul_add]

def sparse5 (a : Addr) := sparseEnergy (treeAt (join (tilt a) a)) (treeAt (tilt a))

theorem sparse5_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) : val u (sparse5 a) = 6912 * around u 5 a := by
  rw [sparse5,sparse_val hn hg hu (core_tree (tilting hx).2) (core_tree (tilting hx).1),
    around_five_at hn hg hu hx]
  ring

end Bilayer.Dynamic.Six
