module

public import Bilayer.Twelve.Parts
public import Bilayer.Twelve.FlatRoutes

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.Flat

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

def group0 : List Mask4 :=
  [(0, 0, 0, 0), (0, 1, 0, 0), (0, 1, 2, 3)]

def group1 : List Mask4 :=
  [(0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 2, 6)]

def group2 : List Mask4 :=
  [(0, 1, 2, 7), (0, 1, 2, 8), (0, 1, 2, 9)]

def group3 : List Mask4 :=
  [(0, 1, 2, 10), (0, 1, 2, 11), (0, 1, 3, 4)]

def group4 : List Mask4 :=
  [(0, 1, 3, 5), (0, 1, 3, 6), (0, 1, 3, 7)]

def group5 : List Mask4 :=
  [(0, 1, 3, 8), (0, 1, 3, 9), (0, 1, 3, 10)]

def group6 : List Mask4 :=
  [(0, 1, 3, 11), (0, 1, 4, 5), (0, 1, 4, 6)]

def group7 : List Mask4 :=
  [(0, 1, 4, 7), (0, 1, 4, 8), (0, 1, 4, 9)]

def group8 : List Mask4 :=
  [(0, 1, 4, 10), (0, 1, 4, 11), (0, 1, 5, 6)]

def group9 : List Mask4 :=
  [(0, 1, 5, 7), (0, 1, 5, 8), (0, 1, 5, 9)]

def group10 : List Mask4 :=
  [(0, 1, 5, 10), (0, 1, 5, 11), (0, 1, 6, 7)]

def group11 : List Mask4 :=
  [(0, 1, 6, 8), (0, 1, 6, 9), (0, 1, 6, 10)]

def group12 : List Mask4 :=
  [(0, 1, 6, 11), (0, 1, 7, 8), (0, 1, 7, 9)]

def group13 : List Mask4 :=
  [(0, 1, 7, 10), (0, 1, 7, 11), (0, 1, 8, 9)]

def group14 : List Mask4 :=
  [(0, 1, 8, 10), (0, 1, 8, 11), (0, 1, 9, 10)]

def group15 : List Mask4 :=
  [(0, 1, 9, 11), (0, 1, 10, 11), (0, 2, 0, 0)]

def group16 : List Mask4 :=
  [(0, 2, 1, 3), (0, 2, 1, 4), (0, 2, 1, 5)]

def group17 : List Mask4 :=
  [(0, 2, 1, 6), (0, 2, 1, 7), (0, 2, 1, 8)]

def group18 : List Mask4 :=
  [(0, 2, 1, 9), (0, 2, 1, 10), (0, 2, 1, 11)]

def group19 : List Mask4 :=
  [(0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 3, 6)]

def group20 : List Mask4 :=
  [(0, 2, 3, 7), (0, 2, 3, 8), (0, 2, 3, 9)]

def group21 : List Mask4 :=
  [(0, 2, 3, 10), (0, 2, 3, 11), (0, 2, 4, 5)]

def group22 : List Mask4 :=
  [(0, 2, 4, 6), (0, 2, 4, 7), (0, 2, 4, 8)]

def group23 : List Mask4 :=
  [(0, 2, 4, 9), (0, 2, 4, 10), (0, 2, 4, 11)]

def group24 : List Mask4 :=
  [(0, 2, 5, 6), (0, 2, 5, 7), (0, 2, 5, 8)]

def group25 : List Mask4 :=
  [(0, 2, 5, 9), (0, 2, 5, 10), (0, 2, 5, 11)]

def group26 : List Mask4 :=
  [(0, 2, 6, 7), (0, 2, 6, 8), (0, 2, 6, 9)]

def group27 : List Mask4 :=
  [(0, 2, 6, 10), (0, 2, 6, 11), (0, 2, 7, 8)]

def group28 : List Mask4 :=
  [(0, 2, 7, 9), (0, 2, 7, 10), (0, 2, 7, 11)]

def group29 : List Mask4 :=
  [(0, 2, 8, 10), (0, 2, 8, 11), (0, 2, 9, 10)]

def group30 : List Mask4 :=
  [(0, 2, 9, 11), (0, 3, 0, 0), (0, 3, 1, 2)]

def group31 : List Mask4 :=
  [(0, 3, 1, 4), (0, 3, 1, 5), (0, 3, 1, 6)]

def group32 : List Mask4 :=
  [(0, 3, 1, 7), (0, 3, 1, 8), (0, 3, 1, 9)]

def group33 : List Mask4 :=
  [(0, 3, 1, 10), (0, 3, 1, 11), (0, 3, 4, 5)]

def group34 : List Mask4 :=
  [(0, 3, 4, 6), (0, 3, 4, 7), (0, 3, 4, 8)]

def group35 : List Mask4 :=
  [(0, 3, 4, 9), (0, 3, 4, 10), (0, 3, 4, 11)]

def group36 : List Mask4 :=
  [(0, 3, 5, 6), (0, 3, 5, 8), (0, 3, 5, 9)]

def group37 : List Mask4 :=
  [(0, 3, 5, 10), (0, 3, 5, 11), (0, 3, 8, 11)]

def group38 : List Mask4 :=
  [(0, 3, 9, 10), (0, 4, 0, 0), (0, 4, 1, 2)]

def group39 : List Mask4 :=
  [(0, 4, 1, 5), (0, 4, 1, 6), (0, 4, 1, 7)]

def group40 : List Mask4 :=
  [(0, 4, 1, 8), (0, 4, 1, 9), (0, 4, 1, 10)]

def group41 : List Mask4 :=
  [(0, 4, 1, 11), (0, 4, 2, 5), (0, 4, 2, 6)]

def group42 : List Mask4 :=
  [(0, 4, 2, 7), (0, 4, 2, 8), (0, 4, 2, 9)]

def group43 : List Mask4 :=
  [(0, 4, 2, 10), (0, 4, 2, 11), (0, 4, 3, 5)]

def group44 : List Mask4 :=
  [(0, 4, 3, 6), (0, 4, 3, 7), (0, 4, 3, 8)]

def group45 : List Mask4 :=
  [(0, 4, 3, 9), (0, 4, 3, 10), (0, 4, 3, 11)]

def group46 : List Mask4 :=
  [(0, 4, 5, 6), (0, 4, 5, 7), (0, 4, 5, 8)]

def group47 : List Mask4 :=
  [(0, 4, 5, 9), (0, 4, 5, 10), (0, 4, 5, 11)]

def group48 : List Mask4 :=
  [(0, 4, 6, 7), (0, 4, 6, 8), (0, 4, 6, 9)]

def group49 : List Mask4 :=
  [(0, 4, 6, 10), (0, 4, 6, 11), (0, 4, 7, 8)]

def group50 : List Mask4 :=
  [(0, 4, 7, 9), (0, 4, 7, 10), (0, 4, 7, 11)]

def group51 : List Mask4 :=
  [(0, 4, 9, 10), (0, 5, 0, 0), (0, 5, 1, 2)]

def group52 : List Mask4 :=
  [(0, 5, 1, 4), (0, 5, 1, 6), (0, 5, 1, 7)]

def group53 : List Mask4 :=
  [(0, 5, 1, 8), (0, 5, 1, 9), (0, 5, 1, 10)]

def group54 : List Mask4 :=
  [(0, 5, 1, 11), (0, 5, 2, 4), (0, 5, 2, 6)]

def group55 : List Mask4 :=
  [(0, 5, 2, 7), (0, 5, 2, 8), (0, 5, 2, 9)]

def group56 : List Mask4 :=
  [(0, 5, 2, 10), (0, 5, 2, 11), (0, 5, 3, 4)]

def group57 : List Mask4 :=
  [(0, 5, 3, 6), (0, 5, 3, 8), (0, 5, 3, 9)]

def group58 : List Mask4 :=
  [(0, 5, 3, 10), (0, 5, 3, 11), (0, 5, 4, 6)]

def group59 : List Mask4 :=
  [(0, 5, 4, 7), (0, 5, 4, 9), (0, 5, 4, 10)]

def group60 : List Mask4 :=
  [(0, 5, 4, 11), (0, 5, 6, 7), (0, 5, 6, 8)]

def group61 : List Mask4 :=
  [(0, 5, 6, 9), (0, 5, 6, 10), (0, 5, 6, 11)]

def group62 : List Mask4 :=
  [(0, 5, 7, 8), (0, 5, 7, 9), (0, 5, 7, 10)]

def group63 : List Mask4 :=
  [(0, 5, 9, 10), (0, 6, 0, 0), (0, 6, 1, 2)]

def group64 : List Mask4 :=
  [(0, 6, 1, 4), (0, 6, 1, 5), (0, 6, 1, 7)]

def group65 : List Mask4 :=
  [(0, 6, 1, 8), (0, 6, 1, 9), (0, 6, 1, 10)]

def group66 : List Mask4 :=
  [(0, 6, 1, 11), (0, 6, 2, 4), (0, 6, 2, 5)]

def group67 : List Mask4 :=
  [(0, 6, 2, 7), (0, 6, 2, 8), (0, 6, 2, 9)]

def group68 : List Mask4 :=
  [(0, 6, 2, 10), (0, 6, 2, 11), (0, 6, 3, 4)]

def group69 : List Mask4 :=
  [(0, 6, 3, 5), (0, 6, 3, 8), (0, 6, 3, 9)]

def group70 : List Mask4 :=
  [(0, 6, 3, 10), (0, 6, 3, 11), (0, 6, 4, 5)]

def group71 : List Mask4 :=
  [(0, 6, 4, 7), (0, 6, 4, 9), (0, 6, 4, 10)]

def group72 : List Mask4 :=
  [(0, 6, 4, 11), (0, 6, 5, 7), (0, 6, 5, 9)]

def group73 : List Mask4 :=
  [(0, 6, 5, 10), (0, 6, 5, 11), (0, 6, 7, 8)]

def group74 : List Mask4 :=
  [(0, 6, 7, 9), (0, 6, 7, 10), (0, 6, 9, 10)]

def group75 : List Mask4 :=
  [(0, 7, 0, 0), (0, 7, 1, 2), (0, 7, 1, 4)]

def group76 : List Mask4 :=
  [(0, 7, 1, 5), (0, 7, 1, 6), (0, 7, 1, 8)]

def group77 : List Mask4 :=
  [(0, 7, 1, 9), (0, 7, 1, 10), (0, 7, 1, 11)]

def group78 : List Mask4 :=
  [(0, 7, 2, 4), (0, 7, 2, 5), (0, 7, 2, 6)]

def group79 : List Mask4 :=
  [(0, 7, 2, 8), (0, 7, 2, 9), (0, 7, 2, 10)]

def group80 : List Mask4 :=
  [(0, 7, 2, 11), (0, 7, 3, 4), (0, 7, 3, 8)]

def group81 : List Mask4 :=
  [(0, 7, 3, 9), (0, 7, 3, 10), (0, 7, 3, 11)]

def group82 : List Mask4 :=
  [(0, 7, 4, 5), (0, 7, 4, 6), (0, 7, 4, 9)]

def group83 : List Mask4 :=
  [(0, 7, 4, 10), (0, 7, 4, 11), (0, 7, 5, 6)]

def group84 : List Mask4 :=
  [(0, 7, 5, 9), (0, 7, 5, 10), (0, 7, 6, 9)]

def group85 : List Mask4 :=
  [(0, 7, 6, 10), (0, 7, 9, 10), (0, 8, 0, 0)]

def group86 : List Mask4 :=
  [(0, 8, 1, 2), (0, 8, 1, 4), (0, 8, 1, 5)]

def group87 : List Mask4 :=
  [(0, 8, 1, 6), (0, 8, 1, 7), (0, 8, 1, 9)]

def group88 : List Mask4 :=
  [(0, 8, 1, 10), (0, 8, 1, 11), (0, 8, 2, 4)]

def group89 : List Mask4 :=
  [(0, 8, 2, 5), (0, 8, 2, 6), (0, 8, 2, 7)]

def group90 : List Mask4 :=
  [(0, 8, 2, 10), (0, 8, 2, 11), (0, 8, 3, 11)]

def group91 : List Mask4 :=
  [(0, 8, 4, 5), (0, 8, 4, 6), (0, 8, 4, 7)]

def group92 : List Mask4 :=
  [(0, 8, 5, 6), (0, 8, 5, 7), (0, 8, 6, 7)]

def group93 : List Mask4 :=
  [(0, 9, 0, 0), (0, 9, 1, 2), (0, 9, 1, 4)]

def group94 : List Mask4 :=
  [(0, 9, 1, 5), (0, 9, 1, 6), (0, 9, 1, 7)]

def group95 : List Mask4 :=
  [(0, 9, 1, 8), (0, 9, 1, 10), (0, 9, 1, 11)]

def group96 : List Mask4 :=
  [(0, 9, 2, 4), (0, 9, 2, 5), (0, 9, 2, 6)]

def group97 : List Mask4 :=
  [(0, 9, 2, 7), (0, 9, 2, 8), (0, 9, 2, 10)]

def group98 : List Mask4 :=
  [(0, 9, 2, 11), (0, 9, 3, 8), (0, 9, 3, 10)]

def group99 : List Mask4 :=
  [(0, 9, 4, 5), (0, 9, 4, 6), (0, 9, 4, 7)]

def group100 : List Mask4 :=
  [(0, 9, 4, 10), (0, 9, 5, 6), (0, 9, 5, 7)]

def group101 : List Mask4 :=
  [(0, 9, 5, 10), (0, 9, 6, 7), (0, 9, 6, 10)]

def group102 : List Mask4 :=
  [(0, 9, 7, 10), (0, 10, 0, 0), (0, 10, 1, 2)]

def group103 : List Mask4 :=
  [(0, 10, 1, 4), (0, 10, 1, 5), (0, 10, 1, 6)]

def group104 : List Mask4 :=
  [(0, 10, 1, 7), (0, 10, 1, 9), (0, 10, 1, 11)]

def group105 : List Mask4 :=
  [(0, 10, 2, 4), (0, 10, 2, 5), (0, 10, 2, 6)]

def group106 : List Mask4 :=
  [(0, 10, 2, 7), (0, 10, 2, 8), (0, 10, 2, 9)]

def group107 : List Mask4 :=
  [(0, 10, 3, 8), (0, 10, 3, 9), (0, 10, 4, 5)]

def group108 : List Mask4 :=
  [(0, 10, 4, 6), (0, 10, 4, 7), (0, 10, 4, 9)]

def group109 : List Mask4 :=
  [(0, 10, 5, 6), (0, 10, 5, 7), (0, 10, 5, 9)]

def group110 : List Mask4 :=
  [(0, 10, 6, 7), (0, 10, 6, 9), (0, 10, 7, 9)]

def group111 : List Mask4 :=
  [(0, 11, 0, 0), (0, 11, 1, 2), (0, 11, 1, 4)]

def group112 : List Mask4 :=
  [(0, 11, 1, 5), (0, 11, 1, 6), (0, 11, 1, 7)]

def group113 : List Mask4 :=
  [(0, 11, 1, 9), (0, 11, 1, 10), (0, 11, 2, 4)]

def group114 : List Mask4 :=
  [(0, 11, 2, 5), (0, 11, 2, 6), (0, 11, 2, 7)]

def group115 : List Mask4 :=
  [(0, 11, 2, 9), (0, 11, 3, 8), (0, 11, 4, 5)]

def group116 : List Mask4 :=
  [(0, 11, 4, 6), (0, 11, 4, 7), (0, 11, 5, 6)]

def group117 : List Mask4 :=
  [(1, 2, 0, 0), (1, 2, 4, 5), (1, 2, 4, 6)]

def group118 : List Mask4 :=
  [(1, 2, 4, 7), (1, 2, 4, 9), (1, 2, 4, 10)]

def group119 : List Mask4 :=
  [(1, 2, 5, 6), (1, 2, 5, 9), (1, 2, 5, 10)]

def group120 : List Mask4 :=
  [(1, 2, 9, 10), (1, 4, 0, 0), (1, 4, 2, 5)]

def group121 : List Mask4 :=
  [(1, 4, 2, 6), (1, 4, 2, 7), (1, 4, 2, 9)]

def group122 : List Mask4 :=
  [(1, 4, 2, 10), (1, 4, 5, 6), (1, 4, 5, 7)]

def group123 : List Mask4 :=
  [(1, 4, 5, 9), (1, 4, 5, 10), (1, 4, 6, 7)]

def group124 : List Mask4 :=
  [(1, 4, 6, 9), (1, 4, 6, 10), (1, 4, 7, 9)]

def group125 : List Mask4 :=
  [(1, 4, 7, 10), (1, 5, 0, 0), (1, 5, 2, 4)]

def group126 : List Mask4 :=
  [(1, 5, 2, 6), (1, 5, 2, 9), (1, 5, 2, 10)]

def group127 : List Mask4 :=
  [(1, 5, 4, 6), (1, 5, 4, 7), (1, 5, 4, 10)]

def group128 : List Mask4 :=
  [(1, 5, 6, 7), (1, 5, 6, 9), (1, 5, 6, 10)]

def group129 : List Mask4 :=
  [(1, 5, 7, 9), (1, 6, 0, 0), (1, 6, 2, 4)]

def group130 : List Mask4 :=
  [(1, 6, 2, 5), (1, 6, 2, 9), (1, 6, 2, 10)]

def group131 : List Mask4 :=
  [(1, 6, 4, 5), (1, 6, 4, 7), (1, 6, 4, 10)]

def group132 : List Mask4 :=
  [(1, 6, 5, 7), (1, 6, 5, 10), (1, 6, 7, 9)]

def group133 : List Mask4 :=
  [(1, 7, 0, 0), (1, 7, 2, 4), (1, 7, 2, 9)]

def group134 : List Mask4 :=
  [(1, 7, 2, 10), (1, 7, 4, 5), (1, 7, 4, 6)]

def group135 : List Mask4 :=
  [(1, 7, 4, 10), (1, 7, 5, 6), (1, 9, 0, 0)]

def group136 : List Mask4 :=
  [(1, 9, 2, 10), (1, 9, 4, 5), (1, 9, 4, 6)]

def group137 : List Mask4 :=
  [(1, 9, 4, 7), (1, 9, 5, 6), (1, 9, 5, 7)]

def group138 : List Mask4 :=
  [(1, 9, 6, 7), (1, 10, 0, 0), (1, 10, 2, 9)]

def group139 : List Mask4 :=
  [(1, 10, 4, 5), (1, 10, 4, 6), (1, 10, 4, 7)]

def group140 : List Mask4 :=
  [(1, 10, 5, 6), (4, 5, 0, 0), (4, 5, 6, 7)]

def group141 : List Mask4 :=
  [(4, 6, 0, 0), (4, 6, 5, 7), (4, 7, 0, 0)]

def group142 : List Mask4 :=
  [(4, 7, 5, 6), (5, 6, 0, 0)]

def masks :=
  (((((((group0 ++ group1) ++ (group2 ++ group3)) ++ ((group4 ++ group5) ++ (group6 ++ group7))) ++ (((group8 ++ group9) ++ (group10 ++ group11)) ++ ((group12 ++ group13) ++ (group14 ++ (group15 ++ group16))))) ++ ((((group17 ++ group18) ++ (group19 ++ group20)) ++ ((group21 ++ group22) ++ (group23 ++ (group24 ++ group25)))) ++ (((group26 ++ group27) ++ (group28 ++ group29)) ++ ((group30 ++ group31) ++ (group32 ++ (group33 ++ group34)))))) ++ (((((group35 ++ group36) ++ (group37 ++ group38)) ++ ((group39 ++ group40) ++ (group41 ++ (group42 ++ group43)))) ++ (((group44 ++ group45) ++ (group46 ++ group47)) ++ ((group48 ++ group49) ++ (group50 ++ (group51 ++ group52))))) ++ ((((group53 ++ group54) ++ (group55 ++ group56)) ++ ((group57 ++ group58) ++ (group59 ++ (group60 ++ group61)))) ++ (((group62 ++ group63) ++ (group64 ++ group65)) ++ ((group66 ++ group67) ++ (group68 ++ (group69 ++ group70))))))) ++ ((((((group71 ++ group72) ++ (group73 ++ group74)) ++ ((group75 ++ group76) ++ (group77 ++ (group78 ++ group79)))) ++ (((group80 ++ group81) ++ (group82 ++ group83)) ++ ((group84 ++ group85) ++ (group86 ++ (group87 ++ group88))))) ++ ((((group89 ++ group90) ++ (group91 ++ group92)) ++ ((group93 ++ group94) ++ (group95 ++ (group96 ++ group97)))) ++ (((group98 ++ group99) ++ (group100 ++ group101)) ++ ((group102 ++ group103) ++ (group104 ++ (group105 ++ group106)))))) ++ (((((group107 ++ group108) ++ (group109 ++ group110)) ++ ((group111 ++ group112) ++ (group113 ++ (group114 ++ group115)))) ++ (((group116 ++ group117) ++ (group118 ++ group119)) ++ ((group120 ++ group121) ++ (group122 ++ (group123 ++ group124))))) ++ ((((group125 ++ group126) ++ (group127 ++ group128)) ++ ((group129 ++ group130) ++ (group131 ++ (group132 ++ group133)))) ++ (((group134 ++ group135) ++ (group136 ++ group137)) ++ ((group138 ++ group139) ++ (group140 ++ (group141 ++ group142))))))))

end Bilayer.Block.Twelve.Flat
