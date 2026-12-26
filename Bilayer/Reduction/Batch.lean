module

public import Bilayer.Reduction.Stamp
public import XXZ.Measures.All

/-! Check the 151 displaced moments on layer zero, in the given batch order.
Only integer checks and combinatorial data from the Radial modules are used. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Sheet
open Bands.Spins.Radial
open Bands.Spins (vec0 vec1 vec2 vec3 good0 good1 good2 good3)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private theorem holdm0_0_0 : certified codes 0 0 0 m0_0_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_0_0) (b:=rm0_0_0) (hrep:=hm0_0_0)
    (u:=0) (v:=0) names rules fm0_0_0 sm0_0_0 vec0_ok vec0_ok good0 good0
    zm0_0_0 shiftLm0_0_0 shiftRm0_0_0 exactm0_0_0

private theorem holdm0_1_0 : certified codes 0 1 0 m0_1_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_1_0) (b:=rm0_1_0) (hrep:=hm0_1_0)
    (u:=1) (v:=0) names rules fm0_1_0 sm0_1_0 vec0_ok vec0_ok good0 good0
    zm0_1_0 shiftLm0_1_0 shiftRm0_1_0 exactm0_1_0

private theorem holdm0_1_1 : certified codes 0 1 1 m0_1_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_1_1) (b:=rm0_1_1) (hrep:=hm0_1_1)
    (u:=1) (v:=1) names rules fm0_1_1 sm0_1_1 vec0_ok vec0_ok good0 good0
    zm0_1_1 shiftLm0_1_1 shiftRm0_1_1 exactm0_1_1

private theorem holdm0_2_0 : certified codes 0 2 0 m0_2_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_2_0) (b:=rm0_2_0) (hrep:=hm0_2_0)
    (u:=2) (v:=0) names rules fm0_2_0 sm0_2_0 vec0_ok vec0_ok good0 good0
    zm0_2_0 shiftLm0_2_0 shiftRm0_2_0 exactm0_2_0

private theorem holdm0_2_1 : certified codes 0 2 1 m0_2_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_2_1) (b:=rm0_2_1) (hrep:=hm0_2_1)
    (u:=2) (v:=1) names rules fm0_2_1 sm0_2_1 vec0_ok vec0_ok good0 good0
    zm0_2_1 shiftLm0_2_1 shiftRm0_2_1 exactm0_2_1

private theorem holdm0_2_2 : certified codes 0 2 2 m0_2_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_2_2) (b:=rm0_2_2) (hrep:=hm0_2_2)
    (u:=2) (v:=2) names rules fm0_2_2 sm0_2_2 vec0_ok vec0_ok good0 good0
    zm0_2_2 shiftLm0_2_2 shiftRm0_2_2 exactm0_2_2

private theorem holdm0_3_0 : certified codes 0 3 0 m0_3_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_3_0) (b:=rm0_3_0) (hrep:=hm0_3_0)
    (u:=3) (v:=0) names rules fm0_3_0 sm0_3_0 vec0_ok vec0_ok good0 good0
    zm0_3_0 shiftLm0_3_0 shiftRm0_3_0 exactm0_3_0

private theorem holdm0_3_1 : certified codes 0 3 1 m0_3_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_3_1) (b:=rm0_3_1) (hrep:=hm0_3_1)
    (u:=3) (v:=1) names rules fm0_3_1 sm0_3_1 vec0_ok vec0_ok good0 good0
    zm0_3_1 shiftLm0_3_1 shiftRm0_3_1 exactm0_3_1

private theorem holdm0_3_2 : certified codes 0 3 2 m0_3_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_3_2) (b:=rm0_3_2) (hrep:=hm0_3_2)
    (u:=3) (v:=2) names rules fm0_3_2 sm0_3_2 vec0_ok vec0_ok good0 good0
    zm0_3_2 shiftLm0_3_2 shiftRm0_3_2 exactm0_3_2

private theorem holdm0_3_3 : certified codes 0 3 3 m0_3_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_3_3) (b:=rm0_3_3) (hrep:=hm0_3_3)
    (u:=3) (v:=3) names rules fm0_3_3 sm0_3_3 vec0_ok vec0_ok good0 good0
    zm0_3_3 shiftLm0_3_3 shiftRm0_3_3 exactm0_3_3

private theorem holdm0_4_0 : certified codes 0 4 0 m0_4_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_4_0) (b:=rm0_4_0) (hrep:=hm0_4_0)
    (u:=4) (v:=0) names rules fm0_4_0 sm0_4_0 vec0_ok vec0_ok good0 good0
    zm0_4_0 shiftLm0_4_0 shiftRm0_4_0 exactm0_4_0

private theorem holdm0_4_1 : certified codes 0 4 1 m0_4_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_4_1) (b:=rm0_4_1) (hrep:=hm0_4_1)
    (u:=4) (v:=1) names rules fm0_4_1 sm0_4_1 vec0_ok vec0_ok good0 good0
    zm0_4_1 shiftLm0_4_1 shiftRm0_4_1 exactm0_4_1

private theorem holdm0_4_2 : certified codes 0 4 2 m0_4_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_4_2) (b:=rm0_4_2) (hrep:=hm0_4_2)
    (u:=4) (v:=2) names rules fm0_4_2 sm0_4_2 vec0_ok vec0_ok good0 good0
    zm0_4_2 shiftLm0_4_2 shiftRm0_4_2 exactm0_4_2

private theorem holdm0_4_3 : certified codes 0 4 3 m0_4_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_4_3) (b:=rm0_4_3) (hrep:=hm0_4_3)
    (u:=4) (v:=3) names rules fm0_4_3 sm0_4_3 vec0_ok vec0_ok good0 good0
    zm0_4_3 shiftLm0_4_3 shiftRm0_4_3 exactm0_4_3

private theorem holdm0_4_4 : certified codes 0 4 4 m0_4_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_4_4) (b:=rm0_4_4) (hrep:=hm0_4_4)
    (u:=4) (v:=4) names rules fm0_4_4 sm0_4_4 vec0_ok vec0_ok good0 good0
    zm0_4_4 shiftLm0_4_4 shiftRm0_4_4 exactm0_4_4

private theorem holdm0_5_0 : certified codes 0 5 0 m0_5_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_0) (b:=rm0_5_0) (hrep:=hm0_5_0)
    (u:=5) (v:=0) names rules fm0_5_0 sm0_5_0 vec0_ok vec0_ok good0 good0
    zm0_5_0 shiftLm0_5_0 shiftRm0_5_0 exactm0_5_0

private theorem holdm0_5_1 : certified codes 0 5 1 m0_5_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_1) (b:=rm0_5_1) (hrep:=hm0_5_1)
    (u:=5) (v:=1) names rules fm0_5_1 sm0_5_1 vec0_ok vec0_ok good0 good0
    zm0_5_1 shiftLm0_5_1 shiftRm0_5_1 exactm0_5_1

private theorem holdm0_5_2 : certified codes 0 5 2 m0_5_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_2) (b:=rm0_5_2) (hrep:=hm0_5_2)
    (u:=5) (v:=2) names rules fm0_5_2 sm0_5_2 vec0_ok vec0_ok good0 good0
    zm0_5_2 shiftLm0_5_2 shiftRm0_5_2 exactm0_5_2

private theorem holdm0_5_3 : certified codes 0 5 3 m0_5_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_3) (b:=rm0_5_3) (hrep:=hm0_5_3)
    (u:=5) (v:=3) names rules fm0_5_3 sm0_5_3 vec0_ok vec0_ok good0 good0
    zm0_5_3 shiftLm0_5_3 shiftRm0_5_3 exactm0_5_3

private theorem holdm0_5_4 : certified codes 0 5 4 m0_5_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_4) (b:=rm0_5_4) (hrep:=hm0_5_4)
    (u:=5) (v:=4) names rules fm0_5_4 sm0_5_4 vec0_ok vec0_ok good0 good0
    zm0_5_4 shiftLm0_5_4 shiftRm0_5_4 exactm0_5_4

private theorem group0 : Covers codes batch0 :=
  (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=4) (hrep:=m0_5_4) holdm0_5_4
   (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=3) (hrep:=m0_5_3) holdm0_5_3
   (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=2) (hrep:=m0_5_2) holdm0_5_2
   (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=1) (hrep:=m0_5_1) holdm0_5_1
   (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=0) (hrep:=m0_5_0) holdm0_5_0
   (Covers.cons (D:=codes) (n:=0) (u:=4) (v:=4) (hrep:=m0_4_4) holdm0_4_4
   (Covers.cons (D:=codes) (n:=0) (u:=4) (v:=3) (hrep:=m0_4_3) holdm0_4_3
   (Covers.cons (D:=codes) (n:=0) (u:=4) (v:=2) (hrep:=m0_4_2) holdm0_4_2
   (Covers.cons (D:=codes) (n:=0) (u:=4) (v:=1) (hrep:=m0_4_1) holdm0_4_1
   (Covers.cons (D:=codes) (n:=0) (u:=4) (v:=0) (hrep:=m0_4_0) holdm0_4_0
   (Covers.cons (D:=codes) (n:=0) (u:=3) (v:=3) (hrep:=m0_3_3) holdm0_3_3
   (Covers.cons (D:=codes) (n:=0) (u:=3) (v:=2) (hrep:=m0_3_2) holdm0_3_2
   (Covers.cons (D:=codes) (n:=0) (u:=3) (v:=1) (hrep:=m0_3_1) holdm0_3_1
   (Covers.cons (D:=codes) (n:=0) (u:=3) (v:=0) (hrep:=m0_3_0) holdm0_3_0
   (Covers.cons (D:=codes) (n:=0) (u:=2) (v:=2) (hrep:=m0_2_2) holdm0_2_2
   (Covers.cons (D:=codes) (n:=0) (u:=2) (v:=1) (hrep:=m0_2_1) holdm0_2_1
   (Covers.cons (D:=codes) (n:=0) (u:=2) (v:=0) (hrep:=m0_2_0) holdm0_2_0
   (Covers.cons (D:=codes) (n:=0) (u:=1) (v:=1) (hrep:=m0_1_1) holdm0_1_1
   (Covers.cons (D:=codes) (n:=0) (u:=1) (v:=0) (hrep:=m0_1_0) holdm0_1_0
   (Covers.cons (D:=codes) (n:=0) (u:=0) (v:=0) (hrep:=m0_0_0) holdm0_0_0
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm0_5_5 : certified codes 0 5 5 m0_5_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_5_5) (b:=rm0_5_5) (hrep:=hm0_5_5)
    (u:=5) (v:=5) names rules fm0_5_5 sm0_5_5 vec0_ok vec0_ok good0 good0
    zm0_5_5 shiftLm0_5_5 shiftRm0_5_5 exactm0_5_5

private theorem holdm0_6_0 : certified codes 0 6 0 m0_6_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_0) (b:=rm0_6_0) (hrep:=hm0_6_0)
    (u:=6) (v:=0) names rules fm0_6_0 sm0_6_0 vec0_ok vec0_ok good0 good0
    zm0_6_0 shiftLm0_6_0 shiftRm0_6_0 exactm0_6_0

private theorem holdm0_6_1 : certified codes 0 6 1 m0_6_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_1) (b:=rm0_6_1) (hrep:=hm0_6_1)
    (u:=6) (v:=1) names rules fm0_6_1 sm0_6_1 vec0_ok vec0_ok good0 good0
    zm0_6_1 shiftLm0_6_1 shiftRm0_6_1 exactm0_6_1

private theorem holdm0_6_2 : certified codes 0 6 2 m0_6_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_2) (b:=rm0_6_2) (hrep:=hm0_6_2)
    (u:=6) (v:=2) names rules fm0_6_2 sm0_6_2 vec0_ok vec0_ok good0 good0
    zm0_6_2 shiftLm0_6_2 shiftRm0_6_2 exactm0_6_2

private theorem holdm0_6_3 : certified codes 0 6 3 m0_6_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_3) (b:=rm0_6_3) (hrep:=hm0_6_3)
    (u:=6) (v:=3) names rules fm0_6_3 sm0_6_3 vec0_ok vec0_ok good0 good0
    zm0_6_3 shiftLm0_6_3 shiftRm0_6_3 exactm0_6_3

private theorem holdm0_6_4 : certified codes 0 6 4 m0_6_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_4) (b:=rm0_6_4) (hrep:=hm0_6_4)
    (u:=6) (v:=4) names rules fm0_6_4 sm0_6_4 vec0_ok vec0_ok good0 good0
    zm0_6_4 shiftLm0_6_4 shiftRm0_6_4 exactm0_6_4

private theorem holdm0_6_5 : certified codes 0 6 5 m0_6_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_5) (b:=rm0_6_5) (hrep:=hm0_6_5)
    (u:=6) (v:=5) names rules fm0_6_5 sm0_6_5 vec0_ok vec0_ok good0 good0
    zm0_6_5 shiftLm0_6_5 shiftRm0_6_5 exactm0_6_5

private theorem holdm0_6_6 : certified codes 0 6 6 m0_6_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_6_6) (b:=rm0_6_6) (hrep:=hm0_6_6)
    (u:=6) (v:=6) names rules fm0_6_6 sm0_6_6 vec0_ok vec0_ok good0 good0
    zm0_6_6 shiftLm0_6_6 shiftRm0_6_6 exactm0_6_6

private theorem holdm0_7_0 : certified codes 0 7 0 m0_7_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_0) (b:=rm0_7_0) (hrep:=hm0_7_0)
    (u:=7) (v:=0) names rules fm0_7_0 sm0_7_0 vec0_ok vec0_ok good0 good0
    zm0_7_0 shiftLm0_7_0 shiftRm0_7_0 exactm0_7_0

private theorem holdm0_7_1 : certified codes 0 7 1 m0_7_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_1) (b:=rm0_7_1) (hrep:=hm0_7_1)
    (u:=7) (v:=1) names rules fm0_7_1 sm0_7_1 vec0_ok vec0_ok good0 good0
    zm0_7_1 shiftLm0_7_1 shiftRm0_7_1 exactm0_7_1

private theorem holdm0_7_2 : certified codes 0 7 2 m0_7_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_2) (b:=rm0_7_2) (hrep:=hm0_7_2)
    (u:=7) (v:=2) names rules fm0_7_2 sm0_7_2 vec0_ok vec0_ok good0 good0
    zm0_7_2 shiftLm0_7_2 shiftRm0_7_2 exactm0_7_2

private theorem holdm0_7_3 : certified codes 0 7 3 m0_7_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_3) (b:=rm0_7_3) (hrep:=hm0_7_3)
    (u:=7) (v:=3) names rules fm0_7_3 sm0_7_3 vec0_ok vec0_ok good0 good0
    zm0_7_3 shiftLm0_7_3 shiftRm0_7_3 exactm0_7_3

private theorem holdm0_7_4 : certified codes 0 7 4 m0_7_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_4) (b:=rm0_7_4) (hrep:=hm0_7_4)
    (u:=7) (v:=4) names rules fm0_7_4 sm0_7_4 vec0_ok vec0_ok good0 good0
    zm0_7_4 shiftLm0_7_4 shiftRm0_7_4 exactm0_7_4

private theorem holdm0_7_5 : certified codes 0 7 5 m0_7_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_5) (b:=rm0_7_5) (hrep:=hm0_7_5)
    (u:=7) (v:=5) names rules fm0_7_5 sm0_7_5 vec0_ok vec0_ok good0 good0
    zm0_7_5 shiftLm0_7_5 shiftRm0_7_5 exactm0_7_5

private theorem holdm0_7_6 : certified codes 0 7 6 m0_7_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_6) (b:=rm0_7_6) (hrep:=hm0_7_6)
    (u:=7) (v:=6) names rules fm0_7_6 sm0_7_6 vec0_ok vec0_ok good0 good0
    zm0_7_6 shiftLm0_7_6 shiftRm0_7_6 exactm0_7_6

private theorem holdm0_7_7 : certified codes 0 7 7 m0_7_7 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_7_7) (b:=rm0_7_7) (hrep:=hm0_7_7)
    (u:=7) (v:=7) names rules fm0_7_7 sm0_7_7 vec0_ok vec0_ok good0 good0
    zm0_7_7 shiftLm0_7_7 shiftRm0_7_7 exactm0_7_7

private theorem holdm0_8_0 : certified codes 0 8 0 m0_8_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_0) (b:=rm0_8_0) (hrep:=hm0_8_0)
    (u:=8) (v:=0) names rules fm0_8_0 sm0_8_0 vec0_ok vec0_ok good0 good0
    zm0_8_0 shiftLm0_8_0 shiftRm0_8_0 exactm0_8_0

private theorem holdm0_8_1 : certified codes 0 8 1 m0_8_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_1) (b:=rm0_8_1) (hrep:=hm0_8_1)
    (u:=8) (v:=1) names rules fm0_8_1 sm0_8_1 vec0_ok vec0_ok good0 good0
    zm0_8_1 shiftLm0_8_1 shiftRm0_8_1 exactm0_8_1

private theorem holdm0_8_2 : certified codes 0 8 2 m0_8_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_2) (b:=rm0_8_2) (hrep:=hm0_8_2)
    (u:=8) (v:=2) names rules fm0_8_2 sm0_8_2 vec0_ok vec0_ok good0 good0
    zm0_8_2 shiftLm0_8_2 shiftRm0_8_2 exactm0_8_2

private theorem holdm0_8_3 : certified codes 0 8 3 m0_8_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_3) (b:=rm0_8_3) (hrep:=hm0_8_3)
    (u:=8) (v:=3) names rules fm0_8_3 sm0_8_3 vec0_ok vec0_ok good0 good0
    zm0_8_3 shiftLm0_8_3 shiftRm0_8_3 exactm0_8_3

private theorem group1 : Covers codes batch1 :=
  (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=3) (hrep:=m0_8_3) holdm0_8_3
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=2) (hrep:=m0_8_2) holdm0_8_2
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=1) (hrep:=m0_8_1) holdm0_8_1
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=0) (hrep:=m0_8_0) holdm0_8_0
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=7) (hrep:=m0_7_7) holdm0_7_7
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=6) (hrep:=m0_7_6) holdm0_7_6
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=5) (hrep:=m0_7_5) holdm0_7_5
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=4) (hrep:=m0_7_4) holdm0_7_4
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=3) (hrep:=m0_7_3) holdm0_7_3
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=2) (hrep:=m0_7_2) holdm0_7_2
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=1) (hrep:=m0_7_1) holdm0_7_1
   (Covers.cons (D:=codes) (n:=0) (u:=7) (v:=0) (hrep:=m0_7_0) holdm0_7_0
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=6) (hrep:=m0_6_6) holdm0_6_6
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=5) (hrep:=m0_6_5) holdm0_6_5
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=4) (hrep:=m0_6_4) holdm0_6_4
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=3) (hrep:=m0_6_3) holdm0_6_3
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=2) (hrep:=m0_6_2) holdm0_6_2
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=1) (hrep:=m0_6_1) holdm0_6_1
   (Covers.cons (D:=codes) (n:=0) (u:=6) (v:=0) (hrep:=m0_6_0) holdm0_6_0
   (Covers.cons (D:=codes) (n:=0) (u:=5) (v:=5) (hrep:=m0_5_5) holdm0_5_5
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm0_8_4 : certified codes 0 8 4 m0_8_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_4) (b:=rm0_8_4) (hrep:=hm0_8_4)
    (u:=8) (v:=4) names rules fm0_8_4 sm0_8_4 vec0_ok vec0_ok good0 good0
    zm0_8_4 shiftLm0_8_4 shiftRm0_8_4 exactm0_8_4

private theorem holdm0_8_5 : certified codes 0 8 5 m0_8_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_5) (b:=rm0_8_5) (hrep:=hm0_8_5)
    (u:=8) (v:=5) names rules fm0_8_5 sm0_8_5 vec0_ok vec0_ok good0 good0
    zm0_8_5 shiftLm0_8_5 shiftRm0_8_5 exactm0_8_5

private theorem holdm0_8_6 : certified codes 0 8 6 m0_8_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_6) (b:=rm0_8_6) (hrep:=hm0_8_6)
    (u:=8) (v:=6) names rules fm0_8_6 sm0_8_6 vec0_ok vec0_ok good0 good0
    zm0_8_6 shiftLm0_8_6 shiftRm0_8_6 exactm0_8_6

private theorem holdm0_8_7 : certified codes 0 8 7 m0_8_7 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_7) (b:=rm0_8_7) (hrep:=hm0_8_7)
    (u:=8) (v:=7) names rules fm0_8_7 sm0_8_7 vec0_ok vec0_ok good0 good0
    zm0_8_7 shiftLm0_8_7 shiftRm0_8_7 exactm0_8_7

private theorem holdm0_8_8 : certified codes 0 8 8 m0_8_8 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_8_8) (b:=rm0_8_8) (hrep:=hm0_8_8)
    (u:=8) (v:=8) names rules fm0_8_8 sm0_8_8 vec0_ok vec0_ok good0 good0
    zm0_8_8 shiftLm0_8_8 shiftRm0_8_8 exactm0_8_8

private theorem holdm0_9_0 : certified codes 0 9 0 m0_9_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_0) (b:=rm0_9_0) (hrep:=hm0_9_0)
    (u:=9) (v:=0) names rules fm0_9_0 sm0_9_0 vec0_ok vec0_ok good0 good0
    zm0_9_0 shiftLm0_9_0 shiftRm0_9_0 exactm0_9_0

private theorem holdm0_9_1 : certified codes 0 9 1 m0_9_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_1) (b:=rm0_9_1) (hrep:=hm0_9_1)
    (u:=9) (v:=1) names rules fm0_9_1 sm0_9_1 vec0_ok vec0_ok good0 good0
    zm0_9_1 shiftLm0_9_1 shiftRm0_9_1 exactm0_9_1

private theorem holdm0_9_2 : certified codes 0 9 2 m0_9_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_2) (b:=rm0_9_2) (hrep:=hm0_9_2)
    (u:=9) (v:=2) names rules fm0_9_2 sm0_9_2 vec0_ok vec0_ok good0 good0
    zm0_9_2 shiftLm0_9_2 shiftRm0_9_2 exactm0_9_2

private theorem holdm0_9_3 : certified codes 0 9 3 m0_9_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_3) (b:=rm0_9_3) (hrep:=hm0_9_3)
    (u:=9) (v:=3) names rules fm0_9_3 sm0_9_3 vec0_ok vec0_ok good0 good0
    zm0_9_3 shiftLm0_9_3 shiftRm0_9_3 exactm0_9_3

private theorem holdm0_9_4 : certified codes 0 9 4 m0_9_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_4) (b:=rm0_9_4) (hrep:=hm0_9_4)
    (u:=9) (v:=4) names rules fm0_9_4 sm0_9_4 vec0_ok vec0_ok good0 good0
    zm0_9_4 shiftLm0_9_4 shiftRm0_9_4 exactm0_9_4

private theorem holdm0_9_5 : certified codes 0 9 5 m0_9_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_5) (b:=rm0_9_5) (hrep:=hm0_9_5)
    (u:=9) (v:=5) names rules fm0_9_5 sm0_9_5 vec0_ok vec0_ok good0 good0
    zm0_9_5 shiftLm0_9_5 shiftRm0_9_5 exactm0_9_5

private theorem holdm0_9_6 : certified codes 0 9 6 m0_9_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_6) (b:=rm0_9_6) (hrep:=hm0_9_6)
    (u:=9) (v:=6) names rules fm0_9_6 sm0_9_6 vec0_ok vec0_ok good0 good0
    zm0_9_6 shiftLm0_9_6 shiftRm0_9_6 exactm0_9_6

private theorem holdm0_9_7 : certified codes 0 9 7 m0_9_7 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_7) (b:=rm0_9_7) (hrep:=hm0_9_7)
    (u:=9) (v:=7) names rules fm0_9_7 sm0_9_7 vec0_ok vec0_ok good0 good0
    zm0_9_7 shiftLm0_9_7 shiftRm0_9_7 exactm0_9_7

private theorem holdm0_9_8 : certified codes 0 9 8 m0_9_8 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_8) (b:=rm0_9_8) (hrep:=hm0_9_8)
    (u:=9) (v:=8) names rules fm0_9_8 sm0_9_8 vec0_ok vec0_ok good0 good0
    zm0_9_8 shiftLm0_9_8 shiftRm0_9_8 exactm0_9_8

private theorem holdm0_9_9 : certified codes 0 9 9 m0_9_9 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_9_9) (b:=rm0_9_9) (hrep:=hm0_9_9)
    (u:=9) (v:=9) names rules fm0_9_9 sm0_9_9 vec0_ok vec0_ok good0 good0
    zm0_9_9 shiftLm0_9_9 shiftRm0_9_9 exactm0_9_9

private theorem holdm0_10_0 : certified codes 0 10 0 m0_10_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_0) (b:=rm0_10_0) (hrep:=hm0_10_0)
    (u:=10) (v:=0) names rules fm0_10_0 sm0_10_0 vec0_ok vec0_ok good0 good0
    zm0_10_0 shiftLm0_10_0 shiftRm0_10_0 exactm0_10_0

private theorem holdm0_10_1 : certified codes 0 10 1 m0_10_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_1) (b:=rm0_10_1) (hrep:=hm0_10_1)
    (u:=10) (v:=1) names rules fm0_10_1 sm0_10_1 vec0_ok vec0_ok good0 good0
    zm0_10_1 shiftLm0_10_1 shiftRm0_10_1 exactm0_10_1

private theorem holdm0_10_2 : certified codes 0 10 2 m0_10_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_2) (b:=rm0_10_2) (hrep:=hm0_10_2)
    (u:=10) (v:=2) names rules fm0_10_2 sm0_10_2 vec0_ok vec0_ok good0 good0
    zm0_10_2 shiftLm0_10_2 shiftRm0_10_2 exactm0_10_2

private theorem holdm0_10_3 : certified codes 0 10 3 m0_10_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_3) (b:=rm0_10_3) (hrep:=hm0_10_3)
    (u:=10) (v:=3) names rules fm0_10_3 sm0_10_3 vec0_ok vec0_ok good0 good0
    zm0_10_3 shiftLm0_10_3 shiftRm0_10_3 exactm0_10_3

private theorem holdm0_10_4 : certified codes 0 10 4 m0_10_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_4) (b:=rm0_10_4) (hrep:=hm0_10_4)
    (u:=10) (v:=4) names rules fm0_10_4 sm0_10_4 vec0_ok vec0_ok good0 good0
    zm0_10_4 shiftLm0_10_4 shiftRm0_10_4 exactm0_10_4

private theorem group2 : Covers codes batch2 :=
  (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=4) (hrep:=m0_10_4) holdm0_10_4
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=3) (hrep:=m0_10_3) holdm0_10_3
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=2) (hrep:=m0_10_2) holdm0_10_2
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=1) (hrep:=m0_10_1) holdm0_10_1
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=0) (hrep:=m0_10_0) holdm0_10_0
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=9) (hrep:=m0_9_9) holdm0_9_9
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=8) (hrep:=m0_9_8) holdm0_9_8
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=7) (hrep:=m0_9_7) holdm0_9_7
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=6) (hrep:=m0_9_6) holdm0_9_6
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=5) (hrep:=m0_9_5) holdm0_9_5
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=4) (hrep:=m0_9_4) holdm0_9_4
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=3) (hrep:=m0_9_3) holdm0_9_3
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=2) (hrep:=m0_9_2) holdm0_9_2
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=1) (hrep:=m0_9_1) holdm0_9_1
   (Covers.cons (D:=codes) (n:=0) (u:=9) (v:=0) (hrep:=m0_9_0) holdm0_9_0
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=8) (hrep:=m0_8_8) holdm0_8_8
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=7) (hrep:=m0_8_7) holdm0_8_7
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=6) (hrep:=m0_8_6) holdm0_8_6
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=5) (hrep:=m0_8_5) holdm0_8_5
   (Covers.cons (D:=codes) (n:=0) (u:=8) (v:=4) (hrep:=m0_8_4) holdm0_8_4
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm0_10_5 : certified codes 0 10 5 m0_10_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_5) (b:=rm0_10_5) (hrep:=hm0_10_5)
    (u:=10) (v:=5) names rules fm0_10_5 sm0_10_5 vec0_ok vec0_ok good0 good0
    zm0_10_5 shiftLm0_10_5 shiftRm0_10_5 exactm0_10_5

private theorem holdm0_10_6 : certified codes 0 10 6 m0_10_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_6) (b:=rm0_10_6) (hrep:=hm0_10_6)
    (u:=10) (v:=6) names rules fm0_10_6 sm0_10_6 vec0_ok vec0_ok good0 good0
    zm0_10_6 shiftLm0_10_6 shiftRm0_10_6 exactm0_10_6

private theorem holdm0_10_7 : certified codes 0 10 7 m0_10_7 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_7) (b:=rm0_10_7) (hrep:=hm0_10_7)
    (u:=10) (v:=7) names rules fm0_10_7 sm0_10_7 vec0_ok vec0_ok good0 good0
    zm0_10_7 shiftLm0_10_7 shiftRm0_10_7 exactm0_10_7

private theorem holdm0_10_8 : certified codes 0 10 8 m0_10_8 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_10_8) (b:=rm0_10_8) (hrep:=hm0_10_8)
    (u:=10) (v:=8) names rules fm0_10_8 sm0_10_8 vec0_ok vec0_ok good0 good0
    zm0_10_8 shiftLm0_10_8 shiftRm0_10_8 exactm0_10_8

private theorem holdm0_11_0 : certified codes 0 11 0 m0_11_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_0) (b:=rm0_11_0) (hrep:=hm0_11_0)
    (u:=11) (v:=0) names rules fm0_11_0 sm0_11_0 vec0_ok vec0_ok good0 good0
    zm0_11_0 shiftLm0_11_0 shiftRm0_11_0 exactm0_11_0

private theorem holdm0_11_1 : certified codes 0 11 1 m0_11_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_1) (b:=rm0_11_1) (hrep:=hm0_11_1)
    (u:=11) (v:=1) names rules fm0_11_1 sm0_11_1 vec0_ok vec0_ok good0 good0
    zm0_11_1 shiftLm0_11_1 shiftRm0_11_1 exactm0_11_1

private theorem holdm0_11_2 : certified codes 0 11 2 m0_11_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_2) (b:=rm0_11_2) (hrep:=hm0_11_2)
    (u:=11) (v:=2) names rules fm0_11_2 sm0_11_2 vec0_ok vec0_ok good0 good0
    zm0_11_2 shiftLm0_11_2 shiftRm0_11_2 exactm0_11_2

private theorem holdm0_11_3 : certified codes 0 11 3 m0_11_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_3) (b:=rm0_11_3) (hrep:=hm0_11_3)
    (u:=11) (v:=3) names rules fm0_11_3 sm0_11_3 vec0_ok vec0_ok good0 good0
    zm0_11_3 shiftLm0_11_3 shiftRm0_11_3 exactm0_11_3

private theorem holdm0_11_4 : certified codes 0 11 4 m0_11_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_4) (b:=rm0_11_4) (hrep:=hm0_11_4)
    (u:=11) (v:=4) names rules fm0_11_4 sm0_11_4 vec0_ok vec0_ok good0 good0
    zm0_11_4 shiftLm0_11_4 shiftRm0_11_4 exactm0_11_4

private theorem holdm0_11_5 : certified codes 0 11 5 m0_11_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_5) (b:=rm0_11_5) (hrep:=hm0_11_5)
    (u:=11) (v:=5) names rules fm0_11_5 sm0_11_5 vec0_ok vec0_ok good0 good0
    zm0_11_5 shiftLm0_11_5 shiftRm0_11_5 exactm0_11_5

private theorem holdm0_11_6 : certified codes 0 11 6 m0_11_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_6) (b:=rm0_11_6) (hrep:=hm0_11_6)
    (u:=11) (v:=6) names rules fm0_11_6 sm0_11_6 vec0_ok vec0_ok good0 good0
    zm0_11_6 shiftLm0_11_6 shiftRm0_11_6 exactm0_11_6

private theorem holdm0_11_7 : certified codes 0 11 7 m0_11_7 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_11_7) (b:=rm0_11_7) (hrep:=hm0_11_7)
    (u:=11) (v:=7) names rules fm0_11_7 sm0_11_7 vec0_ok vec0_ok good0 good0
    zm0_11_7 shiftLm0_11_7 shiftRm0_11_7 exactm0_11_7

private theorem holdm0_12_0 : certified codes 0 12 0 m0_12_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_0) (b:=rm0_12_0) (hrep:=hm0_12_0)
    (u:=12) (v:=0) names rules fm0_12_0 sm0_12_0 vec0_ok vec0_ok good0 good0
    zm0_12_0 shiftLm0_12_0 shiftRm0_12_0 exactm0_12_0

private theorem holdm0_12_1 : certified codes 0 12 1 m0_12_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_1) (b:=rm0_12_1) (hrep:=hm0_12_1)
    (u:=12) (v:=1) names rules fm0_12_1 sm0_12_1 vec0_ok vec0_ok good0 good0
    zm0_12_1 shiftLm0_12_1 shiftRm0_12_1 exactm0_12_1

private theorem holdm0_12_2 : certified codes 0 12 2 m0_12_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_2) (b:=rm0_12_2) (hrep:=hm0_12_2)
    (u:=12) (v:=2) names rules fm0_12_2 sm0_12_2 vec0_ok vec0_ok good0 good0
    zm0_12_2 shiftLm0_12_2 shiftRm0_12_2 exactm0_12_2

private theorem holdm0_12_3 : certified codes 0 12 3 m0_12_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_3) (b:=rm0_12_3) (hrep:=hm0_12_3)
    (u:=12) (v:=3) names rules fm0_12_3 sm0_12_3 vec0_ok vec0_ok good0 good0
    zm0_12_3 shiftLm0_12_3 shiftRm0_12_3 exactm0_12_3

private theorem holdm0_12_4 : certified codes 0 12 4 m0_12_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_4) (b:=rm0_12_4) (hrep:=hm0_12_4)
    (u:=12) (v:=4) names rules fm0_12_4 sm0_12_4 vec0_ok vec0_ok good0 good0
    zm0_12_4 shiftLm0_12_4 shiftRm0_12_4 exactm0_12_4

private theorem holdm0_12_5 : certified codes 0 12 5 m0_12_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_5) (b:=rm0_12_5) (hrep:=hm0_12_5)
    (u:=12) (v:=5) names rules fm0_12_5 sm0_12_5 vec0_ok vec0_ok good0 good0
    zm0_12_5 shiftLm0_12_5 shiftRm0_12_5 exactm0_12_5

private theorem holdm0_12_6 : certified codes 0 12 6 m0_12_6 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_12_6) (b:=rm0_12_6) (hrep:=hm0_12_6)
    (u:=12) (v:=6) names rules fm0_12_6 sm0_12_6 vec0_ok vec0_ok good0 good0
    zm0_12_6 shiftLm0_12_6 shiftRm0_12_6 exactm0_12_6

private theorem holdm0_13_0 : certified codes 0 13 0 m0_13_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_0) (b:=rm0_13_0) (hrep:=hm0_13_0)
    (u:=13) (v:=0) names rules fm0_13_0 sm0_13_0 vec0_ok vec0_ok good0 good0
    zm0_13_0 shiftLm0_13_0 shiftRm0_13_0 exactm0_13_0

private theorem group3 : Covers codes batch3 :=
  (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=0) (hrep:=m0_13_0) holdm0_13_0
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=6) (hrep:=m0_12_6) holdm0_12_6
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=5) (hrep:=m0_12_5) holdm0_12_5
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=4) (hrep:=m0_12_4) holdm0_12_4
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=3) (hrep:=m0_12_3) holdm0_12_3
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=2) (hrep:=m0_12_2) holdm0_12_2
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=1) (hrep:=m0_12_1) holdm0_12_1
   (Covers.cons (D:=codes) (n:=0) (u:=12) (v:=0) (hrep:=m0_12_0) holdm0_12_0
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=7) (hrep:=m0_11_7) holdm0_11_7
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=6) (hrep:=m0_11_6) holdm0_11_6
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=5) (hrep:=m0_11_5) holdm0_11_5
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=4) (hrep:=m0_11_4) holdm0_11_4
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=3) (hrep:=m0_11_3) holdm0_11_3
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=2) (hrep:=m0_11_2) holdm0_11_2
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=1) (hrep:=m0_11_1) holdm0_11_1
   (Covers.cons (D:=codes) (n:=0) (u:=11) (v:=0) (hrep:=m0_11_0) holdm0_11_0
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=8) (hrep:=m0_10_8) holdm0_10_8
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=7) (hrep:=m0_10_7) holdm0_10_7
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=6) (hrep:=m0_10_6) holdm0_10_6
   (Covers.cons (D:=codes) (n:=0) (u:=10) (v:=5) (hrep:=m0_10_5) holdm0_10_5
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm0_13_1 : certified codes 0 13 1 m0_13_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_1) (b:=rm0_13_1) (hrep:=hm0_13_1)
    (u:=13) (v:=1) names rules fm0_13_1 sm0_13_1 vec0_ok vec0_ok good0 good0
    zm0_13_1 shiftLm0_13_1 shiftRm0_13_1 exactm0_13_1

private theorem holdm0_13_2 : certified codes 0 13 2 m0_13_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_2) (b:=rm0_13_2) (hrep:=hm0_13_2)
    (u:=13) (v:=2) names rules fm0_13_2 sm0_13_2 vec0_ok vec0_ok good0 good0
    zm0_13_2 shiftLm0_13_2 shiftRm0_13_2 exactm0_13_2

private theorem holdm0_13_3 : certified codes 0 13 3 m0_13_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_3) (b:=rm0_13_3) (hrep:=hm0_13_3)
    (u:=13) (v:=3) names rules fm0_13_3 sm0_13_3 vec0_ok vec0_ok good0 good0
    zm0_13_3 shiftLm0_13_3 shiftRm0_13_3 exactm0_13_3

private theorem holdm0_13_4 : certified codes 0 13 4 m0_13_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_4) (b:=rm0_13_4) (hrep:=hm0_13_4)
    (u:=13) (v:=4) names rules fm0_13_4 sm0_13_4 vec0_ok vec0_ok good0 good0
    zm0_13_4 shiftLm0_13_4 shiftRm0_13_4 exactm0_13_4

private theorem holdm0_13_5 : certified codes 0 13 5 m0_13_5 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_13_5) (b:=rm0_13_5) (hrep:=hm0_13_5)
    (u:=13) (v:=5) names rules fm0_13_5 sm0_13_5 vec0_ok vec0_ok good0 good0
    zm0_13_5 shiftLm0_13_5 shiftRm0_13_5 exactm0_13_5

private theorem holdm0_14_0 : certified codes 0 14 0 m0_14_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_14_0) (b:=rm0_14_0) (hrep:=hm0_14_0)
    (u:=14) (v:=0) names rules fm0_14_0 sm0_14_0 vec0_ok vec0_ok good0 good0
    zm0_14_0 shiftLm0_14_0 shiftRm0_14_0 exactm0_14_0

private theorem holdm0_14_1 : certified codes 0 14 1 m0_14_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_14_1) (b:=rm0_14_1) (hrep:=hm0_14_1)
    (u:=14) (v:=1) names rules fm0_14_1 sm0_14_1 vec0_ok vec0_ok good0 good0
    zm0_14_1 shiftLm0_14_1 shiftRm0_14_1 exactm0_14_1

private theorem holdm0_14_2 : certified codes 0 14 2 m0_14_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_14_2) (b:=rm0_14_2) (hrep:=hm0_14_2)
    (u:=14) (v:=2) names rules fm0_14_2 sm0_14_2 vec0_ok vec0_ok good0 good0
    zm0_14_2 shiftLm0_14_2 shiftRm0_14_2 exactm0_14_2

private theorem holdm0_14_3 : certified codes 0 14 3 m0_14_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_14_3) (b:=rm0_14_3) (hrep:=hm0_14_3)
    (u:=14) (v:=3) names rules fm0_14_3 sm0_14_3 vec0_ok vec0_ok good0 good0
    zm0_14_3 shiftLm0_14_3 shiftRm0_14_3 exactm0_14_3

private theorem holdm0_14_4 : certified codes 0 14 4 m0_14_4 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_14_4) (b:=rm0_14_4) (hrep:=hm0_14_4)
    (u:=14) (v:=4) names rules fm0_14_4 sm0_14_4 vec0_ok vec0_ok good0 good0
    zm0_14_4 shiftLm0_14_4 shiftRm0_14_4 exactm0_14_4

private theorem holdm0_15_0 : certified codes 0 15 0 m0_15_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_15_0) (b:=rm0_15_0) (hrep:=hm0_15_0)
    (u:=15) (v:=0) names rules fm0_15_0 sm0_15_0 vec0_ok vec0_ok good0 good0
    zm0_15_0 shiftLm0_15_0 shiftRm0_15_0 exactm0_15_0

private theorem holdm0_15_1 : certified codes 0 15 1 m0_15_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_15_1) (b:=rm0_15_1) (hrep:=hm0_15_1)
    (u:=15) (v:=1) names rules fm0_15_1 sm0_15_1 vec0_ok vec0_ok good0 good0
    zm0_15_1 shiftLm0_15_1 shiftRm0_15_1 exactm0_15_1

private theorem holdm0_15_2 : certified codes 0 15 2 m0_15_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_15_2) (b:=rm0_15_2) (hrep:=hm0_15_2)
    (u:=15) (v:=2) names rules fm0_15_2 sm0_15_2 vec0_ok vec0_ok good0 good0
    zm0_15_2 shiftLm0_15_2 shiftRm0_15_2 exactm0_15_2

private theorem holdm0_15_3 : certified codes 0 15 3 m0_15_3 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_15_3) (b:=rm0_15_3) (hrep:=hm0_15_3)
    (u:=15) (v:=3) names rules fm0_15_3 sm0_15_3 vec0_ok vec0_ok good0 good0
    zm0_15_3 shiftLm0_15_3 shiftRm0_15_3 exactm0_15_3

private theorem holdm0_16_0 : certified codes 0 16 0 m0_16_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_16_0) (b:=rm0_16_0) (hrep:=hm0_16_0)
    (u:=16) (v:=0) names rules fm0_16_0 sm0_16_0 vec0_ok vec0_ok good0 good0
    zm0_16_0 shiftLm0_16_0 shiftRm0_16_0 exactm0_16_0

private theorem holdm0_16_1 : certified codes 0 16 1 m0_16_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_16_1) (b:=rm0_16_1) (hrep:=hm0_16_1)
    (u:=16) (v:=1) names rules fm0_16_1 sm0_16_1 vec0_ok vec0_ok good0 good0
    zm0_16_1 shiftLm0_16_1 shiftRm0_16_1 exactm0_16_1

private theorem holdm0_16_2 : certified codes 0 16 2 m0_16_2 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_16_2) (b:=rm0_16_2) (hrep:=hm0_16_2)
    (u:=16) (v:=2) names rules fm0_16_2 sm0_16_2 vec0_ok vec0_ok good0 good0
    zm0_16_2 shiftLm0_16_2 shiftRm0_16_2 exactm0_16_2

private theorem holdm0_17_0 : certified codes 0 17 0 m0_17_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_17_0) (b:=rm0_17_0) (hrep:=hm0_17_0)
    (u:=17) (v:=0) names rules fm0_17_0 sm0_17_0 vec0_ok vec0_ok good0 good0
    zm0_17_0 shiftLm0_17_0 shiftRm0_17_0 exactm0_17_0

private theorem holdm0_17_1 : certified codes 0 17 1 m0_17_1 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_17_1) (b:=rm0_17_1) (hrep:=hm0_17_1)
    (u:=17) (v:=1) names rules fm0_17_1 sm0_17_1 vec0_ok vec0_ok good0 good0
    zm0_17_1 shiftLm0_17_1 shiftRm0_17_1 exactm0_17_1

private theorem holdm0_18_0 : certified codes 0 18 0 m0_18_0 :=
  stamp (n:=0) (m:=0) (l:=vec0) (r:=vec0) (a:=lm0_18_0) (b:=rm0_18_0) (hrep:=hm0_18_0)
    (u:=18) (v:=0) names rules fm0_18_0 sm0_18_0 vec0_ok vec0_ok good0 good0
    zm0_18_0 shiftLm0_18_0 shiftRm0_18_0 exactm0_18_0

private theorem group4 : Covers codes batch4 :=
  (Covers.cons (D:=codes) (n:=0) (u:=18) (v:=0) (hrep:=m0_18_0) holdm0_18_0
   (Covers.cons (D:=codes) (n:=0) (u:=17) (v:=1) (hrep:=m0_17_1) holdm0_17_1
   (Covers.cons (D:=codes) (n:=0) (u:=17) (v:=0) (hrep:=m0_17_0) holdm0_17_0
   (Covers.cons (D:=codes) (n:=0) (u:=16) (v:=2) (hrep:=m0_16_2) holdm0_16_2
   (Covers.cons (D:=codes) (n:=0) (u:=16) (v:=1) (hrep:=m0_16_1) holdm0_16_1
   (Covers.cons (D:=codes) (n:=0) (u:=16) (v:=0) (hrep:=m0_16_0) holdm0_16_0
   (Covers.cons (D:=codes) (n:=0) (u:=15) (v:=3) (hrep:=m0_15_3) holdm0_15_3
   (Covers.cons (D:=codes) (n:=0) (u:=15) (v:=2) (hrep:=m0_15_2) holdm0_15_2
   (Covers.cons (D:=codes) (n:=0) (u:=15) (v:=1) (hrep:=m0_15_1) holdm0_15_1
   (Covers.cons (D:=codes) (n:=0) (u:=15) (v:=0) (hrep:=m0_15_0) holdm0_15_0
   (Covers.cons (D:=codes) (n:=0) (u:=14) (v:=4) (hrep:=m0_14_4) holdm0_14_4
   (Covers.cons (D:=codes) (n:=0) (u:=14) (v:=3) (hrep:=m0_14_3) holdm0_14_3
   (Covers.cons (D:=codes) (n:=0) (u:=14) (v:=2) (hrep:=m0_14_2) holdm0_14_2
   (Covers.cons (D:=codes) (n:=0) (u:=14) (v:=1) (hrep:=m0_14_1) holdm0_14_1
   (Covers.cons (D:=codes) (n:=0) (u:=14) (v:=0) (hrep:=m0_14_0) holdm0_14_0
   (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=5) (hrep:=m0_13_5) holdm0_13_5
   (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=4) (hrep:=m0_13_4) holdm0_13_4
   (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=3) (hrep:=m0_13_3) holdm0_13_3
   (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=2) (hrep:=m0_13_2) holdm0_13_2
   (Covers.cons (D:=codes) (n:=0) (u:=13) (v:=1) (hrep:=m0_13_1) holdm0_13_1
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm1_0_0 : certified codes 1 0 0 m1_0_0 :=
  stamp (n:=0) (m:=1) (l:=vec0) (r:=vec1) (a:=lm1_0_0) (b:=rm1_0_0) (hrep:=hm1_0_0)
    (u:=0) (v:=0) names rules fm1_0_0 sm1_0_0 vec0_ok vec1_ok good0 good1
    zm1_0_0 shiftLm1_0_0 shiftRm1_0_0 exactm1_0_0

private theorem holdm1_1_0 : certified codes 1 1 0 m1_1_0 :=
  stamp (n:=0) (m:=1) (l:=vec0) (r:=vec1) (a:=lm1_1_0) (b:=rm1_1_0) (hrep:=hm1_1_0)
    (u:=1) (v:=0) names rules fm1_1_0 sm1_1_0 vec0_ok vec1_ok good0 good1
    zm1_1_0 shiftLm1_1_0 shiftRm1_1_0 exactm1_1_0

private theorem group5 : Covers codes batch5 :=
  (Covers.cons (D:=codes) (n:=1) (u:=1) (v:=0) (hrep:=m1_1_0) holdm1_1_0
   (Covers.cons (D:=codes) (n:=1) (u:=0) (v:=0) (hrep:=m1_0_0) holdm1_0_0
   (Covers.nil codes)))

private theorem holdm2_0_0 : certified codes 2 0 0 m2_0_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_0_0) (b:=rm2_0_0) (hrep:=hm2_0_0)
    (u:=0) (v:=0) names rules fm2_0_0 sm2_0_0 vec1_ok vec1_ok good1 good1
    zm2_0_0 shiftLm2_0_0 shiftRm2_0_0 exactm2_0_0

private theorem holdm2_1_0 : certified codes 2 1 0 m2_1_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_1_0) (b:=rm2_1_0) (hrep:=hm2_1_0)
    (u:=1) (v:=0) names rules fm2_1_0 sm2_1_0 vec1_ok vec1_ok good1 good1
    zm2_1_0 shiftLm2_1_0 shiftRm2_1_0 exactm2_1_0

private theorem holdm2_1_1 : certified codes 2 1 1 m2_1_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_1_1) (b:=rm2_1_1) (hrep:=hm2_1_1)
    (u:=1) (v:=1) names rules fm2_1_1 sm2_1_1 vec1_ok vec1_ok good1 good1
    zm2_1_1 shiftLm2_1_1 shiftRm2_1_1 exactm2_1_1

private theorem holdm2_2_0 : certified codes 2 2 0 m2_2_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_2_0) (b:=rm2_2_0) (hrep:=hm2_2_0)
    (u:=2) (v:=0) names rules fm2_2_0 sm2_2_0 vec1_ok vec1_ok good1 good1
    zm2_2_0 shiftLm2_2_0 shiftRm2_2_0 exactm2_2_0

private theorem holdm2_2_1 : certified codes 2 2 1 m2_2_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_2_1) (b:=rm2_2_1) (hrep:=hm2_2_1)
    (u:=2) (v:=1) names rules fm2_2_1 sm2_2_1 vec1_ok vec1_ok good1 good1
    zm2_2_1 shiftLm2_2_1 shiftRm2_2_1 exactm2_2_1

private theorem holdm2_2_2 : certified codes 2 2 2 m2_2_2 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_2_2) (b:=rm2_2_2) (hrep:=hm2_2_2)
    (u:=2) (v:=2) names rules fm2_2_2 sm2_2_2 vec1_ok vec1_ok good1 good1
    zm2_2_2 shiftLm2_2_2 shiftRm2_2_2 exactm2_2_2

private theorem holdm2_3_0 : certified codes 2 3 0 m2_3_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_3_0) (b:=rm2_3_0) (hrep:=hm2_3_0)
    (u:=3) (v:=0) names rules fm2_3_0 sm2_3_0 vec1_ok vec1_ok good1 good1
    zm2_3_0 shiftLm2_3_0 shiftRm2_3_0 exactm2_3_0

private theorem holdm2_3_1 : certified codes 2 3 1 m2_3_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_3_1) (b:=rm2_3_1) (hrep:=hm2_3_1)
    (u:=3) (v:=1) names rules fm2_3_1 sm2_3_1 vec1_ok vec1_ok good1 good1
    zm2_3_1 shiftLm2_3_1 shiftRm2_3_1 exactm2_3_1

private theorem holdm2_3_2 : certified codes 2 3 2 m2_3_2 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_3_2) (b:=rm2_3_2) (hrep:=hm2_3_2)
    (u:=3) (v:=2) names rules fm2_3_2 sm2_3_2 vec1_ok vec1_ok good1 good1
    zm2_3_2 shiftLm2_3_2 shiftRm2_3_2 exactm2_3_2

private theorem holdm2_3_3 : certified codes 2 3 3 m2_3_3 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_3_3) (b:=rm2_3_3) (hrep:=hm2_3_3)
    (u:=3) (v:=3) names rules fm2_3_3 sm2_3_3 vec1_ok vec1_ok good1 good1
    zm2_3_3 shiftLm2_3_3 shiftRm2_3_3 exactm2_3_3

private theorem holdm2_4_0 : certified codes 2 4 0 m2_4_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_4_0) (b:=rm2_4_0) (hrep:=hm2_4_0)
    (u:=4) (v:=0) names rules fm2_4_0 sm2_4_0 vec1_ok vec1_ok good1 good1
    zm2_4_0 shiftLm2_4_0 shiftRm2_4_0 exactm2_4_0

private theorem holdm2_4_1 : certified codes 2 4 1 m2_4_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_4_1) (b:=rm2_4_1) (hrep:=hm2_4_1)
    (u:=4) (v:=1) names rules fm2_4_1 sm2_4_1 vec1_ok vec1_ok good1 good1
    zm2_4_1 shiftLm2_4_1 shiftRm2_4_1 exactm2_4_1

private theorem holdm2_4_2 : certified codes 2 4 2 m2_4_2 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_4_2) (b:=rm2_4_2) (hrep:=hm2_4_2)
    (u:=4) (v:=2) names rules fm2_4_2 sm2_4_2 vec1_ok vec1_ok good1 good1
    zm2_4_2 shiftLm2_4_2 shiftRm2_4_2 exactm2_4_2

private theorem holdm2_4_3 : certified codes 2 4 3 m2_4_3 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_4_3) (b:=rm2_4_3) (hrep:=hm2_4_3)
    (u:=4) (v:=3) names rules fm2_4_3 sm2_4_3 vec1_ok vec1_ok good1 good1
    zm2_4_3 shiftLm2_4_3 shiftRm2_4_3 exactm2_4_3

private theorem holdm2_4_4 : certified codes 2 4 4 m2_4_4 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_4_4) (b:=rm2_4_4) (hrep:=hm2_4_4)
    (u:=4) (v:=4) names rules fm2_4_4 sm2_4_4 vec1_ok vec1_ok good1 good1
    zm2_4_4 shiftLm2_4_4 shiftRm2_4_4 exactm2_4_4

private theorem holdm2_5_0 : certified codes 2 5 0 m2_5_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_5_0) (b:=rm2_5_0) (hrep:=hm2_5_0)
    (u:=5) (v:=0) names rules fm2_5_0 sm2_5_0 vec1_ok vec1_ok good1 good1
    zm2_5_0 shiftLm2_5_0 shiftRm2_5_0 exactm2_5_0

private theorem holdm2_5_1 : certified codes 2 5 1 m2_5_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_5_1) (b:=rm2_5_1) (hrep:=hm2_5_1)
    (u:=5) (v:=1) names rules fm2_5_1 sm2_5_1 vec1_ok vec1_ok good1 good1
    zm2_5_1 shiftLm2_5_1 shiftRm2_5_1 exactm2_5_1

private theorem holdm2_5_2 : certified codes 2 5 2 m2_5_2 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_5_2) (b:=rm2_5_2) (hrep:=hm2_5_2)
    (u:=5) (v:=2) names rules fm2_5_2 sm2_5_2 vec1_ok vec1_ok good1 good1
    zm2_5_2 shiftLm2_5_2 shiftRm2_5_2 exactm2_5_2

private theorem holdm2_5_3 : certified codes 2 5 3 m2_5_3 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_5_3) (b:=rm2_5_3) (hrep:=hm2_5_3)
    (u:=5) (v:=3) names rules fm2_5_3 sm2_5_3 vec1_ok vec1_ok good1 good1
    zm2_5_3 shiftLm2_5_3 shiftRm2_5_3 exactm2_5_3

private theorem holdm2_6_0 : certified codes 2 6 0 m2_6_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_6_0) (b:=rm2_6_0) (hrep:=hm2_6_0)
    (u:=6) (v:=0) names rules fm2_6_0 sm2_6_0 vec1_ok vec1_ok good1 good1
    zm2_6_0 shiftLm2_6_0 shiftRm2_6_0 exactm2_6_0

private theorem group6 : Covers codes batch6 :=
  (Covers.cons (D:=codes) (n:=2) (u:=6) (v:=0) (hrep:=m2_6_0) holdm2_6_0
   (Covers.cons (D:=codes) (n:=2) (u:=5) (v:=3) (hrep:=m2_5_3) holdm2_5_3
   (Covers.cons (D:=codes) (n:=2) (u:=5) (v:=2) (hrep:=m2_5_2) holdm2_5_2
   (Covers.cons (D:=codes) (n:=2) (u:=5) (v:=1) (hrep:=m2_5_1) holdm2_5_1
   (Covers.cons (D:=codes) (n:=2) (u:=5) (v:=0) (hrep:=m2_5_0) holdm2_5_0
   (Covers.cons (D:=codes) (n:=2) (u:=4) (v:=4) (hrep:=m2_4_4) holdm2_4_4
   (Covers.cons (D:=codes) (n:=2) (u:=4) (v:=3) (hrep:=m2_4_3) holdm2_4_3
   (Covers.cons (D:=codes) (n:=2) (u:=4) (v:=2) (hrep:=m2_4_2) holdm2_4_2
   (Covers.cons (D:=codes) (n:=2) (u:=4) (v:=1) (hrep:=m2_4_1) holdm2_4_1
   (Covers.cons (D:=codes) (n:=2) (u:=4) (v:=0) (hrep:=m2_4_0) holdm2_4_0
   (Covers.cons (D:=codes) (n:=2) (u:=3) (v:=3) (hrep:=m2_3_3) holdm2_3_3
   (Covers.cons (D:=codes) (n:=2) (u:=3) (v:=2) (hrep:=m2_3_2) holdm2_3_2
   (Covers.cons (D:=codes) (n:=2) (u:=3) (v:=1) (hrep:=m2_3_1) holdm2_3_1
   (Covers.cons (D:=codes) (n:=2) (u:=3) (v:=0) (hrep:=m2_3_0) holdm2_3_0
   (Covers.cons (D:=codes) (n:=2) (u:=2) (v:=2) (hrep:=m2_2_2) holdm2_2_2
   (Covers.cons (D:=codes) (n:=2) (u:=2) (v:=1) (hrep:=m2_2_1) holdm2_2_1
   (Covers.cons (D:=codes) (n:=2) (u:=2) (v:=0) (hrep:=m2_2_0) holdm2_2_0
   (Covers.cons (D:=codes) (n:=2) (u:=1) (v:=1) (hrep:=m2_1_1) holdm2_1_1
   (Covers.cons (D:=codes) (n:=2) (u:=1) (v:=0) (hrep:=m2_1_0) holdm2_1_0
   (Covers.cons (D:=codes) (n:=2) (u:=0) (v:=0) (hrep:=m2_0_0) holdm2_0_0
   (Covers.nil codes)))))))))))))))))))))

private theorem holdm2_6_1 : certified codes 2 6 1 m2_6_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_6_1) (b:=rm2_6_1) (hrep:=hm2_6_1)
    (u:=6) (v:=1) names rules fm2_6_1 sm2_6_1 vec1_ok vec1_ok good1 good1
    zm2_6_1 shiftLm2_6_1 shiftRm2_6_1 exactm2_6_1

private theorem holdm2_6_2 : certified codes 2 6 2 m2_6_2 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_6_2) (b:=rm2_6_2) (hrep:=hm2_6_2)
    (u:=6) (v:=2) names rules fm2_6_2 sm2_6_2 vec1_ok vec1_ok good1 good1
    zm2_6_2 shiftLm2_6_2 shiftRm2_6_2 exactm2_6_2

private theorem holdm2_7_0 : certified codes 2 7 0 m2_7_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_7_0) (b:=rm2_7_0) (hrep:=hm2_7_0)
    (u:=7) (v:=0) names rules fm2_7_0 sm2_7_0 vec1_ok vec1_ok good1 good1
    zm2_7_0 shiftLm2_7_0 shiftRm2_7_0 exactm2_7_0

private theorem holdm2_7_1 : certified codes 2 7 1 m2_7_1 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_7_1) (b:=rm2_7_1) (hrep:=hm2_7_1)
    (u:=7) (v:=1) names rules fm2_7_1 sm2_7_1 vec1_ok vec1_ok good1 good1
    zm2_7_1 shiftLm2_7_1 shiftRm2_7_1 exactm2_7_1

private theorem holdm2_8_0 : certified codes 2 8 0 m2_8_0 :=
  stamp (n:=1) (m:=1) (l:=vec1) (r:=vec1) (a:=lm2_8_0) (b:=rm2_8_0) (hrep:=hm2_8_0)
    (u:=8) (v:=0) names rules fm2_8_0 sm2_8_0 vec1_ok vec1_ok good1 good1
    zm2_8_0 shiftLm2_8_0 shiftRm2_8_0 exactm2_8_0

private theorem group7 : Covers codes batch7 :=
  (Covers.cons (D:=codes) (n:=2) (u:=8) (v:=0) (hrep:=m2_8_0) holdm2_8_0
   (Covers.cons (D:=codes) (n:=2) (u:=7) (v:=1) (hrep:=m2_7_1) holdm2_7_1
   (Covers.cons (D:=codes) (n:=2) (u:=7) (v:=0) (hrep:=m2_7_0) holdm2_7_0
   (Covers.cons (D:=codes) (n:=2) (u:=6) (v:=2) (hrep:=m2_6_2) holdm2_6_2
   (Covers.cons (D:=codes) (n:=2) (u:=6) (v:=1) (hrep:=m2_6_1) holdm2_6_1
   (Covers.nil codes))))))

private theorem holdm3_0_0 : certified codes 3 0 0 m3_0_0 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_0_0) (b:=rm3_0_0) (hrep:=hm3_0_0)
    (u:=0) (v:=0) names rules fm3_0_0 sm3_0_0 vec1_ok vec2_ok good1 good2
    zm3_0_0 shiftLm3_0_0 shiftRm3_0_0 exactm3_0_0

private theorem holdm3_1_0 : certified codes 3 1 0 m3_1_0 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_1_0) (b:=rm3_1_0) (hrep:=hm3_1_0)
    (u:=1) (v:=0) names rules fm3_1_0 sm3_1_0 vec1_ok vec2_ok good1 good2
    zm3_1_0 shiftLm3_1_0 shiftRm3_1_0 exactm3_1_0

private theorem holdm3_1_1 : certified codes 3 1 1 m3_1_1 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_1_1) (b:=rm3_1_1) (hrep:=hm3_1_1)
    (u:=1) (v:=1) names rules fm3_1_1 sm3_1_1 vec1_ok vec2_ok good1 good2
    zm3_1_1 shiftLm3_1_1 shiftRm3_1_1 exactm3_1_1

private theorem holdm3_2_0 : certified codes 3 2 0 m3_2_0 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_2_0) (b:=rm3_2_0) (hrep:=hm3_2_0)
    (u:=2) (v:=0) names rules fm3_2_0 sm3_2_0 vec1_ok vec2_ok good1 good2
    zm3_2_0 shiftLm3_2_0 shiftRm3_2_0 exactm3_2_0

private theorem holdm3_2_1 : certified codes 3 2 1 m3_2_1 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_2_1) (b:=rm3_2_1) (hrep:=hm3_2_1)
    (u:=2) (v:=1) names rules fm3_2_1 sm3_2_1 vec1_ok vec2_ok good1 good2
    zm3_2_1 shiftLm3_2_1 shiftRm3_2_1 exactm3_2_1

private theorem holdm3_3_0 : certified codes 3 3 0 m3_3_0 :=
  stamp (n:=1) (m:=2) (l:=vec1) (r:=vec2) (a:=lm3_3_0) (b:=rm3_3_0) (hrep:=hm3_3_0)
    (u:=3) (v:=0) names rules fm3_3_0 sm3_3_0 vec1_ok vec2_ok good1 good2
    zm3_3_0 shiftLm3_3_0 shiftRm3_3_0 exactm3_3_0

private theorem group8 : Covers codes batch8 :=
  (Covers.cons (D:=codes) (n:=3) (u:=3) (v:=0) (hrep:=m3_3_0) holdm3_3_0
   (Covers.cons (D:=codes) (n:=3) (u:=2) (v:=1) (hrep:=m3_2_1) holdm3_2_1
   (Covers.cons (D:=codes) (n:=3) (u:=2) (v:=0) (hrep:=m3_2_0) holdm3_2_0
   (Covers.cons (D:=codes) (n:=3) (u:=1) (v:=1) (hrep:=m3_1_1) holdm3_1_1
   (Covers.cons (D:=codes) (n:=3) (u:=1) (v:=0) (hrep:=m3_1_0) holdm3_1_0
   (Covers.cons (D:=codes) (n:=3) (u:=0) (v:=0) (hrep:=m3_0_0) holdm3_0_0
   (Covers.nil codes)))))))

private theorem holdm4_0_0 : certified codes 4 0 0 m4_0_0 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_0_0) (b:=rm4_0_0) (hrep:=hm4_0_0)
    (u:=0) (v:=0) names rules fm4_0_0 sm4_0_0 vec2_ok vec2_ok good2 good2
    zm4_0_0 shiftLm4_0_0 shiftRm4_0_0 exactm4_0_0

private theorem group9 : Covers codes batch9 :=
  (Covers.cons (D:=codes) (n:=4) (u:=0) (v:=0) (hrep:=m4_0_0) holdm4_0_0
   (Covers.nil codes))

private theorem holdm4_1_0 : certified codes 4 1 0 m4_1_0 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_1_0) (b:=rm4_1_0) (hrep:=hm4_1_0)
    (u:=1) (v:=0) names rules fm4_1_0 sm4_1_0 vec2_ok vec2_ok good2 good2
    zm4_1_0 shiftLm4_1_0 shiftRm4_1_0 exactm4_1_0

private theorem group10 : Covers codes batch10 :=
  (Covers.cons (D:=codes) (n:=4) (u:=1) (v:=0) (hrep:=m4_1_0) holdm4_1_0
   (Covers.nil codes))

private theorem holdm4_1_1 : certified codes 4 1 1 m4_1_1 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_1_1) (b:=rm4_1_1) (hrep:=hm4_1_1)
    (u:=1) (v:=1) names rules fm4_1_1 sm4_1_1 vec2_ok vec2_ok good2 good2
    zm4_1_1 shiftLm4_1_1 shiftRm4_1_1 exactm4_1_1

private theorem group11 : Covers codes batch11 :=
  (Covers.cons (D:=codes) (n:=4) (u:=1) (v:=1) (hrep:=m4_1_1) holdm4_1_1
   (Covers.nil codes))

private theorem holdm4_2_0 : certified codes 4 2 0 m4_2_0 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_2_0) (b:=rm4_2_0) (hrep:=hm4_2_0)
    (u:=2) (v:=0) names rules fm4_2_0 sm4_2_0 vec2_ok vec2_ok good2 good2
    zm4_2_0 shiftLm4_2_0 shiftRm4_2_0 exactm4_2_0

private theorem group12 : Covers codes batch12 :=
  (Covers.cons (D:=codes) (n:=4) (u:=2) (v:=0) (hrep:=m4_2_0) holdm4_2_0
   (Covers.nil codes))

private theorem holdm4_2_1 : certified codes 4 2 1 m4_2_1 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_2_1) (b:=rm4_2_1) (hrep:=hm4_2_1)
    (u:=2) (v:=1) names rules fm4_2_1 sm4_2_1 vec2_ok vec2_ok good2 good2
    zm4_2_1 shiftLm4_2_1 shiftRm4_2_1 exactm4_2_1

private theorem group13 : Covers codes batch13 :=
  (Covers.cons (D:=codes) (n:=4) (u:=2) (v:=1) (hrep:=m4_2_1) holdm4_2_1
   (Covers.nil codes))

private theorem holdm4_3_0 : certified codes 4 3 0 m4_3_0 :=
  stamp (n:=2) (m:=2) (l:=vec2) (r:=vec2) (a:=lm4_3_0) (b:=rm4_3_0) (hrep:=hm4_3_0)
    (u:=3) (v:=0) names rules fm4_3_0 sm4_3_0 vec2_ok vec2_ok good2 good2
    zm4_3_0 shiftLm4_3_0 shiftRm4_3_0 exactm4_3_0

private theorem group14 : Covers codes batch14 :=
  (Covers.cons (D:=codes) (n:=4) (u:=3) (v:=0) (hrep:=m4_3_0) holdm4_3_0
   (Covers.nil codes))

private theorem holdm5_0_0 : certified codes 5 0 0 m5_0_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_0_0) (b:=rm5_0_0) (hrep:=hm5_0_0)
    (u:=0) (v:=0) names rules fm5_0_0 sm5_0_0 vec2_ok vec3_ok good2 good3
    zm5_0_0 shiftLm5_0_0 shiftRm5_0_0 exactm5_0_0

private theorem group15 : Covers codes batch15 :=
  (Covers.cons (D:=codes) (n:=5) (u:=0) (v:=0) (hrep:=m5_0_0) holdm5_0_0
   (Covers.nil codes))

private theorem holdm5_1_0 : certified codes 5 1 0 m5_1_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_1_0) (b:=rm5_1_0) (hrep:=hm5_1_0)
    (u:=1) (v:=0) names rules fm5_1_0 sm5_1_0 vec2_ok vec3_ok good2 good3
    zm5_1_0 shiftLm5_1_0 shiftRm5_1_0 exactm5_1_0

private theorem group16 : Covers codes batch16 :=
  (Covers.cons (D:=codes) (n:=5) (u:=1) (v:=0) (hrep:=m5_1_0) holdm5_1_0
   (Covers.nil codes))

private theorem holdm5_1_1 : certified codes 5 1 1 m5_1_1 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_1_1) (b:=rm5_1_1) (hrep:=hm5_1_1)
    (u:=1) (v:=1) names rules fm5_1_1 sm5_1_1 vec2_ok vec3_ok good2 good3
    zm5_1_1 shiftLm5_1_1 shiftRm5_1_1 exactm5_1_1

private theorem group17 : Covers codes batch17 :=
  (Covers.cons (D:=codes) (n:=5) (u:=1) (v:=1) (hrep:=m5_1_1) holdm5_1_1
   (Covers.nil codes))

private theorem holdm5_2_0 : certified codes 5 2 0 m5_2_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_2_0) (b:=rm5_2_0) (hrep:=hm5_2_0)
    (u:=2) (v:=0) names rules fm5_2_0 sm5_2_0 vec2_ok vec3_ok good2 good3
    zm5_2_0 shiftLm5_2_0 shiftRm5_2_0 exactm5_2_0

private theorem group18 : Covers codes batch18 :=
  (Covers.cons (D:=codes) (n:=5) (u:=2) (v:=0) (hrep:=m5_2_0) holdm5_2_0
   (Covers.nil codes))

private theorem holdm5_2_1 : certified codes 5 2 1 m5_2_1 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_2_1) (b:=rm5_2_1) (hrep:=hm5_2_1)
    (u:=2) (v:=1) names rules fm5_2_1 sm5_2_1 vec2_ok vec3_ok good2 good3
    zm5_2_1 shiftLm5_2_1 shiftRm5_2_1 exactm5_2_1

private theorem group19 : Covers codes batch19 :=
  (Covers.cons (D:=codes) (n:=5) (u:=2) (v:=1) (hrep:=m5_2_1) holdm5_2_1
   (Covers.nil codes))

private theorem holdm5_2_2 : certified codes 5 2 2 m5_2_2 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_2_2) (b:=rm5_2_2) (hrep:=hm5_2_2)
    (u:=2) (v:=2) names rules fm5_2_2 sm5_2_2 vec2_ok vec3_ok good2 good3
    zm5_2_2 shiftLm5_2_2 shiftRm5_2_2 exactm5_2_2

private theorem group20 : Covers codes batch20 :=
  (Covers.cons (D:=codes) (n:=5) (u:=2) (v:=2) (hrep:=m5_2_2) holdm5_2_2
   (Covers.nil codes))

private theorem holdm5_3_0 : certified codes 5 3 0 m5_3_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_3_0) (b:=rm5_3_0) (hrep:=hm5_3_0)
    (u:=3) (v:=0) names rules fm5_3_0 sm5_3_0 vec2_ok vec3_ok good2 good3
    zm5_3_0 shiftLm5_3_0 shiftRm5_3_0 exactm5_3_0

private theorem group21 : Covers codes batch21 :=
  (Covers.cons (D:=codes) (n:=5) (u:=3) (v:=0) (hrep:=m5_3_0) holdm5_3_0
   (Covers.nil codes))

private theorem holdm5_3_1 : certified codes 5 3 1 m5_3_1 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_3_1) (b:=rm5_3_1) (hrep:=hm5_3_1)
    (u:=3) (v:=1) names rules fm5_3_1 sm5_3_1 vec2_ok vec3_ok good2 good3
    zm5_3_1 shiftLm5_3_1 shiftRm5_3_1 exactm5_3_1

private theorem holdm5_3_2 : certified codes 5 3 2 m5_3_2 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_3_2) (b:=rm5_3_2) (hrep:=hm5_3_2)
    (u:=3) (v:=2) names rules fm5_3_2 sm5_3_2 vec2_ok vec3_ok good2 good3
    zm5_3_2 shiftLm5_3_2 shiftRm5_3_2 exactm5_3_2

private theorem holdm5_4_0 : certified codes 5 4 0 m5_4_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_4_0) (b:=rm5_4_0) (hrep:=hm5_4_0)
    (u:=4) (v:=0) names rules fm5_4_0 sm5_4_0 vec2_ok vec3_ok good2 good3
    zm5_4_0 shiftLm5_4_0 shiftRm5_4_0 exactm5_4_0

private theorem holdm5_4_1 : certified codes 5 4 1 m5_4_1 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_4_1) (b:=rm5_4_1) (hrep:=hm5_4_1)
    (u:=4) (v:=1) names rules fm5_4_1 sm5_4_1 vec2_ok vec3_ok good2 good3
    zm5_4_1 shiftLm5_4_1 shiftRm5_4_1 exactm5_4_1

private theorem holdm5_5_0 : certified codes 5 5 0 m5_5_0 :=
  stamp (n:=2) (m:=3) (l:=vec2) (r:=vec3) (a:=lm5_5_0) (b:=rm5_5_0) (hrep:=hm5_5_0)
    (u:=5) (v:=0) names rules fm5_5_0 sm5_5_0 vec2_ok vec3_ok good2 good3
    zm5_5_0 shiftLm5_5_0 shiftRm5_5_0 exactm5_5_0

private theorem group22 : Covers codes batch22 :=
  (Covers.cons (D:=codes) (n:=5) (u:=5) (v:=0) (hrep:=m5_5_0) holdm5_5_0
   (Covers.cons (D:=codes) (n:=5) (u:=4) (v:=1) (hrep:=m5_4_1) holdm5_4_1
   (Covers.cons (D:=codes) (n:=5) (u:=4) (v:=0) (hrep:=m5_4_0) holdm5_4_0
   (Covers.cons (D:=codes) (n:=5) (u:=3) (v:=2) (hrep:=m5_3_2) holdm5_3_2
   (Covers.cons (D:=codes) (n:=5) (u:=3) (v:=1) (hrep:=m5_3_1) holdm5_3_1
   (Covers.nil codes))))))

theorem moments_ok : Covers codes Bands.Spins.Radial.all :=
  (Covers.join group22
   (Covers.join group21
   (Covers.join group20
   (Covers.join group19
   (Covers.join group18
   (Covers.join group17
   (Covers.join group16
   (Covers.join group15
   (Covers.join group14
   (Covers.join group13
   (Covers.join group12
   (Covers.join group11
   (Covers.join group10
   (Covers.join group9
   (Covers.join group8
   (Covers.join group7
   (Covers.join group6
   (Covers.join group5
   (Covers.join group4
   (Covers.join group3
   (Covers.join group2
   (Covers.join group1
   (Covers.join group0
   (Covers.nil codes))))))))))))))))))))))))

end XY.Square.Layers.Sheet
