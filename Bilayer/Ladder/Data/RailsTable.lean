module

public import XXZ.FilmPackage
public import Bilayer.Ladder.Data.RailsColumns
public import Bilayer.Ladder.Data.RailsPort00
public import Bilayer.Ladder.Data.RailsPort01
public import Bilayer.Ladder.Data.RailsPort02
public import Bilayer.Ladder.Data.RailsPort10
public import Bilayer.Ladder.Data.RailsPort11
public import Bilayer.Ladder.Data.RailsPort12
public import Bilayer.Ladder.Data.RailsPort20
public import Bilayer.Ladder.Data.RailsPort21
public import Bilayer.Ladder.Data.RailsPort22
public import Bilayer.Ladder.Data.RailsPort30
public import Bilayer.Ladder.Data.RailsPort31
public import Bilayer.Ladder.Data.RailsPort32

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film

def table (b : Bool) : Col 2 → SquareBand.Bath.Mat (Fin 32) :=
  tensor 2 32 (if b then raw1 else raw0)

def probIn (b : Bool) := prob 32 (↑((2^30)^2:ℕ)) (if b then p1 else p0)

theorem table_ok : Good table probIn := by
  intro b
  cases b
  · refine ⟨lowerRoot 32 (2^30) roots1,?_⟩
    have ht := check_relabel (columnCode 2) station0
    simpa only [rho0,rho1,table,tensor,probIn,amp,Function.comp_def,Bool.false_eq_true,ite_true,ite_false,
      Bool.not_true,Bool.not_false,Nat.cast_pow,Nat.cast_ofNat] using! ht
  · refine ⟨lowerRoot 32 (2^30) roots0,?_⟩
    have ht := check_relabel (columnCode 2) station1
    simpa only [rho0,rho1,table,tensor,probIn,amp,Function.comp_def,Bool.false_eq_true,ite_true,ite_false,
      Bool.not_true,Bool.not_false,Nat.cast_pow,Nat.cast_ofNat] using! ht

def code : Row 5 ≃ Fin 32 := boundaryCode 2

def pack00 : Package 5 :=
  makePort (by decide) code contraction0 wLen0 wOk0 qShape00.2 qBound00 bound00
def pack01 : Package 5 :=
  makePort (by decide) code contraction0 wLen0 wOk0 qShape01.2 qBound01 bound01
def pack02 : Package 5 :=
  makePort (by decide) code contraction0 wLen0 wOk0 qShape02.2 qBound02 bound02
def pack10 : Package 5 :=
  makePort (by decide) code contraction1 wLen1 wOk1 qShape10.2 qBound10 bound10
def pack11 : Package 5 :=
  makePort (by decide) code contraction1 wLen1 wOk1 qShape11.2 qBound11 bound11
def pack12 : Package 5 :=
  makePort (by decide) code contraction1 wLen1 wOk1 qShape12.2 qBound12 bound12
def pack20 : Package 5 :=
  makePort (by decide) code contraction2 wLen2 wOk2 qShape20.2 qBound20 bound20
def pack21 : Package 5 :=
  makePort (by decide) code contraction2 wLen2 wOk2 qShape21.2 qBound21 bound21
def pack22 : Package 5 :=
  makePort (by decide) code contraction2 wLen2 wOk2 qShape22.2 qBound22 bound22
def pack30 : Package 5 :=
  makePort (by decide) code contraction3 wLen3 wOk3 qShape30.2 qBound30 bound30
def pack31 : Package 5 :=
  makePort (by decide) code contraction3 wLen3 wOk3 qShape31.2 qBound31 bound31
def pack32 : Package 5 :=
  makePort (by decide) code contraction3 wLen3 wOk3 qShape32.2 qBound32 bound32

def face0 := triple pack00 pack01 pack02
def face1 := triple pack10 pack11 pack12
def face2 := triple pack20 pack21 pack22
def face3 := triple pack30 pack31 pack32

def plates (d b : Bool) : Axis → Package 5 :=
  if shift d 2 then (if b then face3 else face2) else (if b then face1 else face0)

end SquareBand.Input.Rails
