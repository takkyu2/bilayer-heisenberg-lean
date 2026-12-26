module

public import Bilayer.Spin.Bond

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation


/-! # Positive integer tests for the star

The code for the leaves counts colours 1,2,3 in base five. All the
inequalities are checked for each list of at most four occupied leaves.
Entries at unused indices play no role in the test.
-/

def chip : Color → ℕ := ![0,1,5,25]

def v1 : List ℕ :=
  [1,1,100000,100000,100000,1,3223103180,2621201089,2299632573,1,11064602041,6239441528,
   4690309597,1,1,17621750793,9508060002,1,1,1,24152449526,1,1,1,
   1,1,152751,138291,129893,1,6359707999,4679513867,3817846411,1,1,12942413508,
   8549515650,1,1,1,19503972944,1,1,1,1,1,1,1,
   1,1,2309453343,1626567836,1246344722,1,1,9822781034,7162761300,1,1,1,
   16797876472,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,5375500969,4025536427,1,1,1,14107622383,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,9890406150,1,1,1,1,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,1]

def v2 : List ℕ :=
  [1,1,11064602041,17621750793,24152449526,1,3223103180,6239441528,9508060002,1,100000,2621201089,
   4690309597,1,1,100000,2299632573,1,1,1,100000,1,1,1,
   1,1,6359707999,12942413508,19503972944,1,152751,4679513867,8549515650,1,1,138291,
   3817846411,1,1,1,129893,1,1,1,1,1,1,1,
   1,1,2309453343,9822781034,16797876472,1,1,1626567836,7162761300,1,1,1,
   1246344722,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,5375500969,14107622383,1,1,1,4025536427,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,9890406150,1,1,1,1,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,1]

def v3 : List ℕ :=
  [1,1,205502,214872,219572,1,2654783028,3583738937,4025566320,1,205502,3583738937,
   4446936034,1,1,214872,4025566320,1,1,1,219572,1,1,1,
   1,1,5532403772,5874060179,6038277061,1,5532403772,6703371410,7290453741,1,1,5874060179,
   7290453741,1,1,1,6038277061,1,1,1,1,1,1,1,
   1,1,10064632971,11150651475,11660939571,1,1,11150651475,11884510936,1,1,1,
   11660939571,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,18717341164,19015288829,1,1,1,19015288829,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,29749963763,1,1,1,1,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,1]


def wager (a : Color) (n : ℕ) :=
  1 + (if a = 1 then v1 else if a = 2 then v2 else v3).getD n 0

def row (a b : Color) (n : ℕ) : ℕ :=
  ∑ c : Color, ∑ e : Color, (pairSize a b c e).natAbs * wager c (n - chip b + chip e)

def limit : ℕ → ℕ
  | 0 => 0
  | 1 => 9000
  | 2 => 13584
  | 3 => 18448
  | _ => 23382

def satisfied (a : Color) (v : List Color) : Bool :=
  let m := (v.map chip).sum
  Nat.ble (1000 * (v.map fun b => row a b m).sum) (limit v.length * wager a m)

def casesFor (a : Color) : ℕ → List Color → Bool
  | 0, v => satisfied a v
  | d+1, v => casesFor a d (1::v) && casesFor a d (2::v) && casesFor a d (3::v)

theorem accepted {a : Color} {v : List Color} (hv : ∀ b ∈ v, b ≠ 0) (w : List Color) :
    casesFor a v.length w = true → satisfied a (v.reverse ++ w) = true := by
  induction v generalizing w with
  | nil => simp [casesFor]
  | cons b v ih =>
    have he := hv b (List.mem_cons_self)
    specialize ih (fun c hc => hv c (List.mem_cons_of_mem b hc)) (b::w)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    intro h
    apply ih
    simp only [List.length_cons,casesFor,Bool.and_eq_true] at h
    fin_cases b
    · exact (he rfl).elim
    · exact h.1.1
    · exact h.1.2
    · exact h.2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 90000 in
theorem rows_ok (a : Color) (ha : a ≠ 0) (d : ℕ) (hd : d ≤ 4) :
    casesFor a d [] = true := by
  fin_cases a
  · exact (ha rfl).elim
  all_goals interval_cases d <;> decide +kernel

theorem measured (a : Color) (ha : a ≠ 0) (v : List Color)
    (hv : ∀ b ∈ v, b ≠ 0) (hd : v.length ≤ 4) :
    let m := (v.map chip).sum
    1000 * (v.map fun b => row a b m).sum ≤ limit v.length * wager a m := by
  have h := accepted (a:=a) (v:=v.reverse) (by simpa using hv) []
    (rows_ok a ha _ (by simpa using hd))
  simpa [satisfied,Nat.ble_eq] using h

end Bilayer.Triplet.Cluster.Spin
