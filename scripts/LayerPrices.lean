import Bilayer.Layer.Limit

/- Discovery only. All quantities come from the checked Ledger. No file is
   read by the Lean proof. Keep the signs for signed displacements here. -/

open XY.Square.Bands XY.Square.Bands.Ledger XY.Square.Bands.Spins

def writeCoefficients : IO Unit := do
  IO.println s!"normalization {origin Singlet.coefficients} {Factor.unitPrice}"
  IO.println s!"offset {Singlet.result.2} {common}"
  for k in List.range 3 do
    for i in List.range 26 do
      for j in List.range 26 do
        let a := Singlet.terms k i j
        if a != 0 then IO.println s!"{2*k} {i} {j} {a}"
    for z in cells (2*k+1) do
      let a := price (unroll Singlet.result.1) (k+1) z
      if a != 0 then IO.println s!"{2*k+1} {z.1} {z.2} {a}"

#eval writeCoefficients
