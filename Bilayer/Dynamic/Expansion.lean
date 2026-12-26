module

public import Bilayer.Dynamic.Linear

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Symbolic expansion at orders two and three -/

namespace Lin

def zpair (i j k l : Addr) : Lin :=
  if i=k ∧ j=l then diff (c 0 6) (mul 2 (s i j))
  else if i=l ∧ j=k then mul (-1) (diff (c 0 6) (mul 2 (s i j)))
  else diff (f i k j l) (f i l j k)

def zsign (i j r : Addr) : ℤ := if r=i then -2 else if r=j then 2 else 0

def zcheck (r i j k l : Addr) :=
  let direct := mul 2 (diff (s r i) (s r j))
  let path := fun i j k => diff (f r k i j) (f r j i k)
  if j=k then (if i=l then direct else path i j l)
  else if j=l then (if i=k then direct else path i j k)
  else if i=k then mul (-1) (path j i l)
  else if i=l then mul (-1) (path j i k)
  else []

def zmixed (i j r k l : Addr) :=
  mul (zsign i j r) (f i j k l) ++ zcheck r i j k l

def zpath (i j k l m : Addr) :=
  diff (zmixed i j m k l) (zmixed i j l k m)

def zout (i j k l m : Addr) :=
  if m=k then mul (2*(zsign i j k - zsign i j l)) (s i j) else zpath i j k l m

def zin (i j k l m : Addr) :=
  if m=l then [] else zpath i j l k m

def zfan (x : Addr) (H : Addr → Lin) :=
  shift (H (join x vertical)) ++ H (join x east) ++ H (join x north) ++
    H (join x west) ++ H (join x south)

def ztwo (x : Addr) :=
  zfan x (fun j => zfan home (fun l => zpair x j home l))

def zthree (x : Addr) :=
  zfan x (fun j => zfan home (fun l =>
    diff (zfan l (zout x j home l)) (zfan home (zin x j home l))))

variable {u : Wave (box n g)} (hn : 12 < side n) (hu : mass u = 1)

theorem val_zsign (i j r : Addr) : (zsign i j r : ℝ) = signAt i j r := by
  simp [zsign,signAt,apply_ite ((↑) : ℤ → ℝ)]

theorem val_zfan (i : Addr) (H : Addr → Lin) :
    val u (zfan i H) = fan g i (fun j => val u (H j)) := by simp only [zfan,val_append,val_shift,fan]

include hn hu

theorem val_zpair (i j k l : Addr) : val u (zpair i j k l) = pairForm (S u) (F u) i j k l := by
  simp [zpair,pairForm,apply_ite (val u),hu,hn]

theorem val_zcheck (r i j k l : Addr) :
    val u (zcheck r i j k l) = checkEdge (S u) (F u) r i j k l := by
  simp [zcheck,checkEdge,apply_ite (val u),hu,hn]

theorem val_zmixed (i j r k l : Addr) :
    val u (zmixed i j r k l) = mixed (S u) (F u) i j r k l := by
  simp only [zmixed,mixed,val_append,val_mul,val_zsign,val_f hn hu,val_zcheck hn hu]

theorem val_zpath (i j k l m : Addr) :
    val u (zpath i j k l m) = pathForm (S u) (F u) i j k l m := by
  simp only [zpath,pathForm,val_diff,val_zmixed hn hu]

theorem val_zout (i j k l m : Addr) :
    val u (zout i j k l m) = outForm (S u) (F u) i j k l m := by
  simp [zout,outForm,apply_ite (val u),val_zsign,val_zpath hn hu,hu]

theorem val_zin (i j k l m : Addr) :
    val u (zin i j k l m) = inForm (S u) (F u) i j k l m := by
  simp only [zin,inForm,apply_ite (val u),val_nil,val_zpath hn hu]

theorem val_ztwo (x : Addr) : val u (ztwo x) = two g (S u) (F u) x := by
  simp only [ztwo,two,val_zfan,val_zpair hn hu]

theorem val_zthree (x : Addr) : val u (zthree x) = three g (S u) (F u) x := by
  simp only [zthree,three,val_zfan,val_diff,val_zout hn hu,val_zin hn hu]

end Lin
end Bilayer.Dynamic
