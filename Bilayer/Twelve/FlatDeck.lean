module

public import Bilayer.Twelve.FlatMasks

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.Flat

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

open Classical Finset Filter Topology
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

def boxMapSites : Pin → Addr :=
  ![((-1,-1),false),((-1,0),true),((-1,1),false),((-1,2),true),((0,-1),true),((0,0),false),((0,1),true),((0,2),false),((1,-1),false),((1,0),true),((1,1),false),((1,2),true)]

def boxMap : Chart Pin where
  atSite := boxMapSites
  apart := by unfold Function.Injective; decide +kernel
  close := by intro i; fin_cases i <;> norm_num [boxMapSites,Near,Pauli.Patch.Inside]

def rows0 : List Lin :=
  [[(0,0,16)],
   [(0,0,8),(27,0,8)],
   [(0,0,4),(27,0,8),(675150,0,4)]]

theorem row0 : columns false boxMap group0 = rows0 := by
  exact eq_of_beq (by decide +kernel)

def rows1 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(136270,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(59188,0,4)],
   [(0,0,4),(27,0,8),(79222,0,4)]]

theorem row1 : columns false boxMap group1 = rows1 := by
  exact eq_of_beq (by decide +kernel)

def rows2 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(675156,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(5203636,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5139238,0,4)]]

theorem row2 : columns false boxMap group2 = rows2 := by
  exact eq_of_beq (by decide +kernel)

def rows3 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(5203604,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(675198,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(144876,0,4)]]

theorem row3 : columns false boxMap group3 = rows3 := by
  exact eq_of_beq (by decide +kernel)

def rows4 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(87438,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(686820,0,4)],
   [(0,0,4),(27,0,8),(1496478,0,4)]]

theorem row4 : columns false boxMap group4 = rows4 := by
  exact eq_of_beq (by decide +kernel)

def rows5 : List Lin :=
  [[(0,0,4),(27,0,4),(187,0,4),(8347718,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(5235868,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(6971398,0,4)]]

theorem row5 : columns false boxMap group5 = rows5 := by
  exact eq_of_beq (by decide +kernel)

def rows6 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(9107932,0,4)],
   [(0,0,4),(27,0,8),(144742,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)]]

theorem row6 : columns false boxMap group6 = rows6 := by
  exact eq_of_beq (by decide +kernel)

def rows7 : List Lin :=
  [[(0,0,4),(27,0,4),(171,0,4),(144870,0,4)],
   [(0,0,4),(27,0,8),(79222,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)]]

theorem row7 : columns false boxMap group7 = rows7 := by
  exact eq_of_beq (by decide +kernel)

def rows8 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(79294,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(79380,0,4)],
   [(0,0,4),(27,0,8),(87382,0,4)]]

theorem row8 : columns false boxMap group8 = rows8 := by
  exact eq_of_beq (by decide +kernel)

def rows9 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(87428,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)],
   [(0,0,4),(27,0,8),(79222,0,4)]]

theorem row9 : columns false boxMap group9 = rows9 := by
  exact eq_of_beq (by decide +kernel)

def rows10 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(3396,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(4220,0,4)],
   [(0,0,4),(27,0,8),(1448430,0,4)]]

theorem row10 : columns false boxMap group10 = rows10 := by
  exact eq_of_beq (by decide +kernel)

def rows11 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(5624678,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(5210012,0,4)],
   [(0,0,4),(27,0,8),(6941558,0,4)]]

theorem row11 : columns false boxMap group11 = rows11 := by
  exact eq_of_beq (by decide +kernel)

def rows12 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(1080484,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(8388628,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5268278,0,4)]]

theorem row12 : columns false boxMap group12 = rows12 := by
  exact eq_of_beq (by decide +kernel)

def rows13 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(7008788,0,4)],
   [(0,0,4),(27,0,8),(9150662,0,4)],
   [(0,0,4),(27,0,8),(8528470,0,4)]]

theorem row13 : columns false boxMap group13 = rows13 := by
  exact eq_of_beq (by decide +kernel)

def rows14 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(8528516,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(8528598,0,4)],
   [(0,0,4),(27,0,8),(7136662,0,4)]]

theorem row14 : columns false boxMap group14 = rows14 := by
  exact eq_of_beq (by decide +kernel)

def rows15 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(7136708,0,4)],
   [(0,0,4),(27,0,8),(9322582,0,4)],
   [(0,0,8),(81,0,8)]]

theorem row15 : columns false boxMap group15 = rows15 := by
  exact eq_of_beq (by decide +kernel)

def rows16 : List Lin :=
  [[(0,0,4),(81,0,8),(60634,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(60586,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(69958,0,4)]]

theorem row16 : columns false boxMap group16 = rows16 := by
  exact eq_of_beq (by decide +kernel)

def rows17 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(60586,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(60644,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(60628,0,4)]]

theorem row17 : columns false boxMap group17 = rows17 := by
  exact eq_of_beq (by decide +kernel)

def rows18 : List Lin :=
  [[(0,0,4),(81,0,8),(70004,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(60628,0,4)],
   [(0,0,4),(81,0,4),(97,0,4),(60650,0,4)]]

theorem row18 : columns false boxMap group18 = rows18 := by
  exact eq_of_beq (by decide +kernel)

def rows19 : List Lin :=
  [[(0,0,4),(81,0,4),(177,0,4),(8241882,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(136324,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(14874,0,4)]]

theorem row19 : columns false boxMap group19 = rows19 := by
  exact eq_of_beq (by decide +kernel)

def rows20 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(22132,0,4)],
   [(0,0,4),(81,0,4),(187,0,4),(10663044,0,4)],
   [(0,0,4),(81,0,4),(97,0,4),(8225634,0,4)]]

theorem row20 : columns false boxMap group20 = rows20 := by
  exact eq_of_beq (by decide +kernel)

def rows21 : List Lin :=
  [[(0,0,4),(81,0,4),(91,0,4),(5139284,0,4)],
   [(0,0,4),(81,0,8),(6859874,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)]]

theorem row21 : columns false boxMap group21 = rows21 := by
  exact eq_of_beq (by decide +kernel)

def rows22 : List Lin :=
  [[(0,0,4),(81,0,8),(8274394,0,4)],
   [(0,0,4),(81,0,4),(171,0,4),(8274484,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(5203604,0,4)]]

theorem row22 : columns false boxMap group22 = rows22 := by
  exact eq_of_beq (by decide +kernel)

def rows23 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(6859842,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(5624724,0,4)],
   [(0,0,4),(81,0,4),(177,0,4),(6859986,0,4)]]

theorem row23 : columns false boxMap group23 = rows23 := by
  exact eq_of_beq (by decide +kernel)

def rows24 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(144788,0,4)],
   [(0,0,4),(81,0,8),(145866,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(81642,0,4)]]

theorem row24 : columns false boxMap group24 = rows24 := by
  exact eq_of_beq (by decide +kernel)

def rows25 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(93332,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(81642,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(81700,0,4)]]

theorem row25 : columns false boxMap group25 = rows25 := by
  exact eq_of_beq (by decide +kernel)

def rows26 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(87428,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(5624724,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(6859842,0,4)]]

theorem row26 : columns false boxMap group26 = rows26 := by
  exact eq_of_beq (by decide +kernel)

def rows27 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(5203604,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(1071682,0,4)],
   [(0,0,4),(81,0,4),(177,0,4),(10746314,0,4)]]

theorem row27 : columns false boxMap group27 = rows27 := by
  exact eq_of_beq (by decide +kernel)

def rows28 : List Lin :=
  [[(0,0,4),(81,0,4),(91,0,4),(8315108,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(5210058,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(6941604,0,4)]]

theorem row28 : columns false boxMap group28 = rows28 := by
  exact eq_of_beq (by decide +kernel)

def rows29 : List Lin :=
  [[(0,0,4),(81,0,8),(10988738,0,4)],
   [(0,0,4),(81,0,4),(171,0,4),(10988820,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(8528516,0,4)]]

theorem row29 : columns false boxMap group29 = rows29 := by
  exact eq_of_beq (by decide +kernel)

def rows30 : List Lin :=
  [[(0,0,4),(81,0,8),(8553314,0,4)],
   [(0,0,8),(171,0,8)],
   [(0,0,4),(27,0,4),(171,0,4),(5152078,0,4)]]

theorem row30 : columns false boxMap group30 = rows30 := by
  exact eq_of_beq (by decide +kernel)

def rows31 : List Lin :=
  [[(0,0,4),(33,0,4),(171,0,4),(63540,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(144894,0,4)],
   [(0,0,4),(33,0,4),(171,0,4),(5152084,0,4)]]

theorem row31 : columns false boxMap group31 = rows31 := by
  exact eq_of_beq (by decide +kernel)

def rows32 : List Lin :=
  [[(0,0,4),(91,0,4),(171,0,4),(5152142,0,4)],
   [(0,0,4),(91,0,4),(171,0,4),(693918,0,4)],
   [(0,0,4),(81,0,4),(171,0,4),(693908,0,4)]]

theorem row32 : columns false boxMap group32 = rows32 := by
  exact eq_of_beq (by decide +kernel)

def rows33 : List Lin :=
  [[(0,0,4),(91,0,4),(171,0,4),(5152126,0,4)],
   [(0,0,4),(97,0,4),(171,0,4),(5152148,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(144870,0,4)]]

theorem row33 : columns false boxMap group33 = rows33 := by
  exact eq_of_beq (by decide +kernel)

def rows34 : List Lin :=
  [[(0,0,4),(81,0,4),(171,0,4),(8274484,0,4)],
   [(0,0,4),(171,0,8),(120218190,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(5203686,0,4)]]

theorem row34 : columns false boxMap group34 = rows34 := by
  exact eq_of_beq (by decide +kernel)

def rows35 : List Lin :=
  [[(0,0,4),(33,0,4),(171,0,4),(8307036,0,4)],
   [(0,0,4),(91,0,4),(171,0,4),(10737126,0,4)],
   [(0,0,4),(171,0,4),(177,0,4),(109490580,0,4)]]

theorem row35 : columns false boxMap group35 = rows35 := by
  exact eq_of_beq (by decide +kernel)

def rows36 : List Lin :=
  [[(0,0,4),(27,0,4),(171,0,4),(8282478,0,4)],
   [(0,0,4),(33,0,4),(171,0,4),(1104132,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(1104118,0,4)]]

theorem row36 : columns false boxMap group36 = rows36 := by
  exact eq_of_beq (by decide +kernel)

def rows37 : List Lin :=
  [[(0,0,4),(33,0,4),(171,0,4),(6882084,0,4)],
   [(0,0,4),(91,0,4),(171,0,4),(5624806,0,4)],
   [(0,0,4),(171,0,8),(150719694,0,4)]]

theorem row37 : columns false boxMap group37 = rows37 := by
  exact eq_of_beq (by decide +kernel)

def rows38 : List Lin :=
  [[(0,0,4),(27,0,4),(171,0,4),(11016838,0,4)],
   [(0,0,8),(27,0,8)],
   [(0,0,4),(27,0,8),(79222,0,4)]]

theorem row38 : columns false boxMap group38 = rows38 := by
  exact eq_of_beq (by decide +kernel)

def rows39 : List Lin :=
  [[(0,0,4),(27,0,8),(144742,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(22142,0,4)]]

theorem row39 : columns false boxMap group39 = rows39 := by
  exact eq_of_beq (by decide +kernel)

def rows40 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(136270,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(79294,0,4)]]

theorem row40 : columns false boxMap group40 = rows40 := by
  exact eq_of_beq (by decide +kernel)

def rows41 : List Lin :=
  [[(0,0,4),(27,0,4),(97,0,4),(79300,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)],
   [(0,0,4),(27,0,8),(8528470,0,4)]]

theorem row41 : columns false boxMap group41 = rows41 := by
  exact eq_of_beq (by decide +kernel)

def rows42 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(1496484,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(5203636,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5624678,0,4)]]

theorem row42 : columns false boxMap group42 = rows42 := by
  exact eq_of_beq (by decide +kernel)

def rows43 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(8528516,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(1496526,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(22142,0,4)]]

theorem row43 : columns false boxMap group43 = rows43 := by
  exact eq_of_beq (by decide +kernel)

def rows44 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(1496484,0,4)],
   [(0,0,4),(27,0,8),(122586502,0,4)],
   [(0,0,4),(27,0,4),(187,0,4),(5203702,0,4)]]

theorem row44 : columns false boxMap group44 = rows44 := by
  exact eq_of_beq (by decide +kernel)

def rows45 : List Lin :=
  [[(0,0,4),(27,0,4),(97,0,4),(6941636,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(9150734,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(122586548,0,4)]]

theorem row45 : columns false boxMap group45 = rows45 := by
  exact eq_of_beq (by decide +kernel)

def rows46 : List Lin :=
  [[(0,0,4),(27,0,8),(79222,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(22132,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(59188,0,4)]]

theorem row46 : columns false boxMap group46 = rows46 := by
  exact eq_of_beq (by decide +kernel)

def rows47 : List Lin :=
  [[(0,0,4),(27,0,8),(87382,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(3396,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(4224,0,4)]]

theorem row47 : columns false boxMap group47 = rows47 := by
  exact eq_of_beq (by decide +kernel)

def rows48 : List Lin :=
  [[(0,0,4),(27,0,8),(1496478,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5139238,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(5210012,0,4)]]

theorem row48 : columns false boxMap group48 = rows48 := by
  exact eq_of_beq (by decide +kernel)

def rows49 : List Lin :=
  [[(0,0,4),(27,0,8),(7136662,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(1134052,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(5203692,0,4)]]

theorem row49 : columns false boxMap group49 = rows49 := by
  exact eq_of_beq (by decide +kernel)

def rows50 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(6941614,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(9150676,0,4)],
   [(0,0,4),(27,0,8),(111930742,0,4)]]

theorem row50 : columns false boxMap group50 = rows50 := by
  exact eq_of_beq (by decide +kernel)

def rows51 : List Lin :=
  [[(0,0,4),(27,0,8),(6941558,0,4)],
   [(0,0,8),(33,0,8)],
   [(0,0,4),(27,0,4),(33,0,4),(59188,0,4)]]

theorem row51 : columns false boxMap group51 = rows51 := by
  exact eq_of_beq (by decide +kernel)

def rows52 : List Lin :=
  [[(0,0,4),(33,0,8),(72996,0,4)],
   [(0,0,4),(33,0,8),(59202,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(14884,0,4)]]

theorem row52 : columns false boxMap group52 = rows52 := by
  exact eq_of_beq (by decide +kernel)

def rows53 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(73038,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(60586,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(59260,0,4)]]

theorem row53 : columns false boxMap group53 = rows53 := by
  exact eq_of_beq (by decide +kernel)

def rows54 : List Lin :=
  [[(0,0,4),(33,0,4),(97,0,4),(59266,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(73038,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)]]

theorem row54 : columns false boxMap group54 = rows54 := by
  exact eq_of_beq (by decide +kernel)

def rows55 : List Lin :=
  [[(0,0,4),(33,0,8),(686826,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(96834,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(80836,0,4)]]

theorem row55 : columns false boxMap group55 = rows55 := by
  exact eq_of_beq (by decide +kernel)

def rows56 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(81642,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(686868,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(63546,0,4)]]

theorem row56 : columns false boxMap group56 = rows56 := by
  exact eq_of_beq (by decide +kernel)

def rows57 : List Lin :=
  [[(0,0,4),(33,0,8),(1431466,0,4)],
   [(0,0,4),(33,0,4),(187,0,4),(1462084,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(1424706,0,4)]]

theorem row57 : columns false boxMap group57 = rows57 := by
  exact eq_of_beq (by decide +kernel)

def rows58 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(1434852,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(1506882,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(60586,0,4)]]

theorem row58 : columns false boxMap group58 = rows58 := by
  exact eq_of_beq (by decide +kernel)

def rows59 : List Lin :=
  [[(0,0,4),(33,0,4),(171,0,4),(63540,0,4)],
   [(0,0,4),(33,0,8),(59202,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(59260,0,4)]]

theorem row59 : columns false boxMap group59 = rows59 := by
  exact eq_of_beq (by decide +kernel)

def rows60 : List Lin :=
  [[(0,0,4),(33,0,4),(177,0,4),(59346,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(675156,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(80836,0,4)]]

theorem row60 : columns false boxMap group60 = rows60 := by
  exact eq_of_beq (by decide +kernel)

def rows61 : List Lin :=
  [[(0,0,4),(33,0,8),(2212,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(3396,0,4)],
   [(0,0,4),(33,0,8),(1077546,0,4)]]

theorem row61 : columns false boxMap group61 = rows61 := by
  exact eq_of_beq (by decide +kernel)

def rows62 : List Lin :=
  [[(0,0,4),(33,0,4),(177,0,4),(696234,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(670516,0,4)],
   [(0,0,4),(33,0,8),(677482,0,4)]]

theorem row62 : columns false boxMap group62 = rows62 := by
  exact eq_of_beq (by decide +kernel)

def rows63 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(3396,0,4)],
   [(0,0,8),(91,0,8)],
   [(0,0,4),(27,0,4),(91,0,4),(136270,0,4)]]

theorem row63 : columns false boxMap group63 = rows63 := by
  exact eq_of_beq (by decide +kernel)

def rows64 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(73038,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(73748,0,4)],
   [(0,0,4),(91,0,8),(136334,0,4)]]

theorem row64 : columns false boxMap group64 = rows64 := by
  exact eq_of_beq (by decide +kernel)

def rows65 : List Lin :=
  [[(0,0,4),(91,0,8),(73804,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(73794,0,4)],
   [(0,0,4),(91,0,8),(136318,0,4)]]

theorem row65 : columns false boxMap group65 = rows65 := by
  exact eq_of_beq (by decide +kernel)

def rows66 : List Lin :=
  [[(0,0,4),(91,0,4),(97,0,4),(136340,0,4)],
   [(0,0,4),(91,0,8),(5177854,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(73038,0,4)]]

theorem row66 : columns false boxMap group66 = rows66 := by
  exact eq_of_beq (by decide +kernel)

def rows67 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(14884,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(5177860,0,4)],
   [(0,0,4),(91,0,8),(73804,0,4)]]

theorem row67 : columns false boxMap group67 = rows67 := by
  exact eq_of_beq (by decide +kernel)

def rows68 : List Lin :=
  [[(0,0,4),(81,0,4),(91,0,4),(60628,0,4)],
   [(0,0,4),(91,0,8),(61326,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(5177940,0,4)]]

theorem row68 : columns false boxMap group68 = rows68 := by
  exact eq_of_beq (by decide +kernel)

def rows69 : List Lin :=
  [[(0,0,4),(91,0,8),(73820,0,4)],
   [(0,0,4),(91,0,4),(187,0,4),(5624822,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(96876,0,4)]]

theorem row69 : columns false boxMap group69 = rows69 := by
  exact eq_of_beq (by decide +kernel)

def rows70 : List Lin :=
  [[(0,0,4),(91,0,8),(80878,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(81684,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(136270,0,4)]]

theorem row70 : columns false boxMap group70 = rows70 := by
  exact eq_of_beq (by decide +kernel)

def rows71 : List Lin :=
  [[(0,0,4),(91,0,4),(171,0,4),(5152142,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(5139252,0,4)],
   [(0,0,4),(91,0,8),(5139310,0,4)]]

theorem row71 : columns false boxMap group71 = rows71 := by
  exact eq_of_beq (by decide +kernel)

def rows72 : List Lin :=
  [[(0,0,4),(91,0,4),(177,0,4),(5139396,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(60644,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(70708,0,4)]]

theorem row72 : columns false boxMap group72 = rows72 := by
  exact eq_of_beq (by decide +kernel)

def rows73 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(59260,0,4)],
   [(0,0,4),(91,0,8),(61342,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(5624812,0,4)]]

theorem row73 : columns false boxMap group73 = rows73 := by
  exact eq_of_beq (by decide +kernel)

def rows74 : List Lin :=
  [[(0,0,4),(91,0,8),(80894,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(4198,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(79294,0,4)]]

theorem row74 : columns false boxMap group74 = rows74 := by
  exact eq_of_beq (by decide +kernel)

def rows75 : List Lin :=
  [[(0,0,8),(177,0,8)],
   [(0,0,4),(27,0,4),(177,0,4),(5184228,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(63546,0,4)]]

theorem row75 : columns false boxMap group75 = rows75 := by
  exact eq_of_beq (by decide +kernel)

def rows76 : List Lin :=
  [[(0,0,4),(27,0,4),(177,0,4),(144900,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(8241834,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(1458708,0,4)]]

theorem row76 : columns false boxMap group76 = rows76 := by
  exact eq_of_beq (by decide +kernel)

def rows77 : List Lin :=
  [[(0,0,4),(81,0,4),(177,0,4),(1458698,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(8241876,0,4)],
   [(0,0,4),(97,0,4),(177,0,4),(8225746,0,4)]]

theorem row77 : columns false boxMap group77 = rows77 := by
  exact eq_of_beq (by decide +kernel)

def rows78 : List Lin :=
  [[(0,0,4),(91,0,4),(177,0,4),(5177940,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(5184234,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(144900,0,4)]]

theorem row78 : columns false boxMap group78 = rows78 := by
  exact eq_of_beq (by decide +kernel)

def rows79 : List Lin :=
  [[(0,0,4),(97,0,4),(177,0,4),(5184298,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(5184276,0,4)],
   [(0,0,4),(81,0,4),(177,0,4),(145978,0,4)]]

theorem row79 : columns false boxMap group79 = rows79 := by
  exact eq_of_beq (by decide +kernel)

def rows80 : List Lin :=
  [[(0,0,4),(91,0,4),(177,0,4),(134340,0,4)],
   [(0,0,4),(177,0,8),(104661690,0,4)],
   [(0,0,4),(177,0,4),(187,0,4),(104661700,0,4)]]

theorem row80 : columns false boxMap group80 = rows80 := by
  exact eq_of_beq (by decide +kernel)

def rows81 : List Lin :=
  [[(0,0,4),(97,0,4),(177,0,4),(6904506,0,4)],
   [(0,0,4),(91,0,4),(177,0,4),(73882,0,4)],
   [(0,0,4),(81,0,4),(177,0,4),(15834,0,4)]]

theorem row81 : columns false boxMap group81 = rows81 := by
  exact eq_of_beq (by decide +kernel)

def rows82 : List Lin :=
  [[(0,0,4),(27,0,4),(177,0,4),(144876,0,4)],
   [(0,0,4),(81,0,4),(177,0,4),(8241882,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(8307042,0,4)]]

theorem row82 : columns false boxMap group82 = rows82 := by
  exact eq_of_beq (by decide +kernel)

def rows83 : List Lin :=
  [[(0,0,4),(91,0,4),(177,0,4),(10737132,0,4)],
   [(0,0,4),(177,0,8),(104488146,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(5184228,0,4)]]

theorem row83 : columns false boxMap group83 = rows83 := by
  exact eq_of_beq (by decide +kernel)

def rows84 : List Lin :=
  [[(0,0,4),(27,0,4),(177,0,4),(696220,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(5158506,0,4)],
   [(0,0,4),(33,0,4),(177,0,4),(6874666,0,4)]]

theorem row84 : columns false boxMap group84 = rows84 := by
  exact eq_of_beq (by decide +kernel)

def rows85 : List Lin :=
  [[(0,0,4),(27,0,4),(177,0,4),(87540,0,4)],
   [(0,0,4),(27,0,4),(177,0,4),(6941716,0,4)],
   [(0,0,8),(81,0,8)]]

theorem row85 : columns false boxMap group85 = rows85 := by
  exact eq_of_beq (by decide +kernel)

def rows86 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(5203604,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(60586,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)]]

theorem row86 : columns false boxMap group86 = rows86 := by
  exact eq_of_beq (by decide +kernel)

def rows87 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(6859842,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(6859884,0,4)],
   [(0,0,4),(81,0,8),(8274394,0,4)]]

theorem row87 : columns false boxMap group87 = rows87 := by
  exact eq_of_beq (by decide +kernel)

def rows88 : List Lin :=
  [[(0,0,4),(81,0,4),(91,0,4),(5624724,0,4)],
   [(0,0,4),(81,0,4),(97,0,4),(6859906,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(60628,0,4)]]

theorem row88 : columns false boxMap group88 = rows88 := by
  exact eq_of_beq (by decide +kernel)

def rows89 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(81642,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(8528516,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(9107946,0,4)]]

theorem row89 : columns false boxMap group89 = rows89 := by
  exact eq_of_beq (by decide +kernel)

def rows90 : List Lin :=
  [[(0,0,4),(81,0,8),(10988738,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(9108004,0,4)],
   [(0,0,4),(81,0,8),(152565578,0,4)]]

theorem row90 : columns false boxMap group90 = rows90 := by
  exact eq_of_beq (by decide +kernel)

def rows91 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(69958,0,4)],
   [(0,0,4),(81,0,8),(70004,0,4)],
   [(0,0,4),(81,0,4),(171,0,4),(70086,0,4)]]

theorem row91 : columns false boxMap group91 = rows91 := by
  exact eq_of_beq (by decide +kernel)

def rows92 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(93332,0,4)],
   [(0,0,4),(81,0,8),(93378,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(1609246,0,4)]]

theorem row92 : columns false boxMap group92 = rows92 := by
  exact eq_of_beq (by decide +kernel)

def rows93 : List Lin :=
  [[(0,0,8),(91,0,8)],
   [(0,0,4),(27,0,4),(91,0,4),(5139238,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(73038,0,4)]]

theorem row93 : columns false boxMap group93 = rows93 := by
  exact eq_of_beq (by decide +kernel)

def rows94 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(136270,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(5139252,0,4)],
   [(0,0,4),(91,0,8),(5139294,0,4)]]

theorem row94 : columns false boxMap group94 = rows94 := by
  exact eq_of_beq (by decide +kernel)

def rows95 : List Lin :=
  [[(0,0,4),(91,0,8),(5177854,0,4)],
   [(0,0,4),(91,0,8),(5139310,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(5139316,0,4)]]

theorem row95 : columns false boxMap group95 = rows95 := by
  exact eq_of_beq (by decide +kernel)

def rows96 : List Lin :=
  [[(0,0,4),(91,0,8),(73804,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(80836,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5624678,0,4)]]

theorem row96 : columns false boxMap group96 = rows96 := by
  exact eq_of_beq (by decide +kernel)

def rows97 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(6971412,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(5177860,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(5624724,0,4)]]

theorem row97 : columns false boxMap group97 = rows97 := by
  exact eq_of_beq (by decide +kernel)

def rows98 : List Lin :=
  [[(0,0,4),(91,0,8),(6971470,0,4)],
   [(0,0,4),(91,0,4),(187,0,4),(5177926,0,4)],
   [(0,0,4),(91,0,8),(8980414,0,4)]]

theorem row98 : columns false boxMap group98 = rows98 := by
  exact eq_of_beq (by decide +kernel)

def rows99 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(73748,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(73794,0,4)],
   [(0,0,4),(91,0,4),(171,0,4),(73876,0,4)]]

theorem row99 : columns false boxMap group99 = rows99 := by
  exact eq_of_beq (by decide +kernel)

def rows100 : List Lin :=
  [[(0,0,4),(91,0,8),(136318,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(70708,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(70754,0,4)]]

theorem row100 : columns false boxMap group100 = rows100 := by
  exact eq_of_beq (by decide +kernel)

def rows101 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(59260,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(1092270,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(79294,0,4)]]

theorem row101 : columns false boxMap group101 = rows101 := by
  exact eq_of_beq (by decide +kernel)

def rows102 : List Lin :=
  [[(0,0,4),(33,0,4),(91,0,4),(1431508,0,4)],
   [(0,0,8),(97,0,8)],
   [(0,0,4),(27,0,4),(97,0,4),(5203636,0,4)]]

theorem row102 : columns false boxMap group102 = rows102 := by
  exact eq_of_beq (by decide +kernel)

def rows103 : List Lin :=
  [[(0,0,4),(33,0,4),(97,0,4),(73060,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(96820,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(8225602,0,4)]]

theorem row103 : columns false boxMap group103 = rows103 := by
  exact eq_of_beq (by decide +kernel)

def rows104 : List Lin :=
  [[(0,0,4),(91,0,4),(97,0,4),(8225644,0,4)],
   [(0,0,4),(81,0,4),(97,0,4),(6904410,0,4)],
   [(0,0,4),(97,0,8),(8225666,0,4)]]

theorem row104 : columns false boxMap group104 = rows104 := by
  exact eq_of_beq (by decide +kernel)

def rows105 : List Lin :=
  [[(0,0,4),(91,0,4),(97,0,4),(5177860,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(96834,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(5203636,0,4)]]

theorem row105 : columns false boxMap group105 = rows105 := by
  exact eq_of_beq (by decide +kernel)

def rows106 : List Lin :=
  [[(0,0,4),(33,0,4),(97,0,4),(5210090,0,4)],
   [(0,0,4),(97,0,8),(5591266,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(5177860,0,4)]]

theorem row106 : columns false boxMap group106 = rows106 := by
  exact eq_of_beq (by decide +kernel)

def rows107 : List Lin :=
  [[(0,0,4),(97,0,4),(187,0,4),(5591332,0,4)],
   [(0,0,4),(97,0,8),(6904426,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(96820,0,4)]]

theorem row107 : columns false boxMap group107 = rows107 := by
  exact eq_of_beq (by decide +kernel)

def rows108 : List Lin :=
  [[(0,0,4),(81,0,4),(97,0,4),(6904410,0,4)],
   [(0,0,4),(97,0,4),(171,0,4),(6904500,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(8225602,0,4)]]

theorem row108 : columns false boxMap group108 = rows108 := by
  exact eq_of_beq (by decide +kernel)

def rows109 : List Lin :=
  [[(0,0,4),(27,0,4),(97,0,4),(96820,0,4)],
   [(0,0,4),(81,0,4),(97,0,4),(96866,0,4)],
   [(0,0,4),(27,0,4),(97,0,4),(96820,0,4)]]

theorem row109 : columns false boxMap group109 = rows109 := by
  exact eq_of_beq (by decide +kernel)

def rows110 : List Lin :=
  [[(0,0,4),(27,0,4),(97,0,4),(87460,0,4)],
   [(0,0,4),(33,0,4),(97,0,4),(73060,0,4)],
   [(0,0,4),(91,0,4),(97,0,4),(73826,0,4)]]

theorem row110 : columns false boxMap group110 = rows110 := by
  exact eq_of_beq (by decide +kernel)

def rows111 : List Lin :=
  [[(0,0,8),(187,0,8)],
   [(0,0,4),(27,0,4),(187,0,4),(5203726,0,4)],
   [(0,0,4),(33,0,4),(187,0,4),(63556,0,4)]]

theorem row111 : columns false boxMap group111 = rows111 := by
  exact eq_of_beq (by decide +kernel)

def rows112 : List Lin :=
  [[(0,0,4),(27,0,4),(187,0,4),(144910,0,4)],
   [(0,0,4),(33,0,4),(187,0,4),(8249956,0,4)],
   [(0,0,4),(91,0,4),(187,0,4),(10663054,0,4)]]

theorem row112 : columns false boxMap group112 = rows112 := by
  exact eq_of_beq (by decide +kernel)

def rows113 : List Lin :=
  [[(0,0,4),(81,0,4),(187,0,4),(5611316,0,4)],
   [(0,0,4),(91,0,4),(187,0,4),(10663038,0,4)],
   [(0,0,4),(91,0,4),(187,0,4),(5177950,0,4)]]

theorem row113 : columns false boxMap group113 = rows113 := by
  exact eq_of_beq (by decide +kernel)

def rows114 : List Lin :=
  [[(0,0,4),(33,0,4),(187,0,4),(5223100,0,4)],
   [(0,0,4),(27,0,4),(187,0,4),(1462070,0,4)],
   [(0,0,4),(33,0,4),(187,0,4),(8307052,0,4)]]

theorem row114 : columns false boxMap group114 = rows114 := by
  exact eq_of_beq (by decide +kernel)

def rows115 : List Lin :=
  [[(0,0,4),(91,0,4),(187,0,4),(5611326,0,4)],
   [(0,0,4),(187,0,8),(105328286,0,4)],
   [(0,0,4),(27,0,4),(187,0,4),(144886,0,4)]]

theorem row115 : columns false boxMap group115 = rows115 := by
  exact eq_of_beq (by decide +kernel)

def rows116 : List Lin :=
  [[(0,0,4),(81,0,4),(187,0,4),(6911844,0,4)],
   [(0,0,4),(171,0,4),(187,0,4),(109668222,0,4)],
   [(0,0,4),(27,0,4),(187,0,4),(6911790,0,4)]]

theorem row116 : columns false boxMap group116 = rows116 := by
  exact eq_of_beq (by decide +kernel)

def rows117 : List Lin :=
  [[(0,0,8),(27,0,8)],
   [(0,0,4),(27,0,8),(87382,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)]]

theorem row117 : columns false boxMap group117 = rows117 := by
  exact eq_of_beq (by decide +kernel)

def rows118 : List Lin :=
  [[(0,0,4),(27,0,4),(171,0,4),(8282478,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(5210012,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(5624678,0,4)]]

theorem row118 : columns false boxMap group118 = rows118 := by
  exact eq_of_beq (by decide +kernel)

def rows119 : List Lin :=
  [[(0,0,4),(27,0,8),(144742,0,4)],
   [(0,0,4),(27,0,8),(79222,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(79236,0,4)]]

theorem row119 : columns false boxMap group119 = rows119 := by
  exact eq_of_beq (by decide +kernel)

def rows120 : List Lin :=
  [[(0,0,4),(27,0,8),(8528470,0,4)],
   [(0,0,8),(33,0,8)],
   [(0,0,4),(33,0,8),(59202,0,4)]]

theorem row120 : columns false boxMap group120 = rows120 := by
  exact eq_of_beq (by decide +kernel)

def rows121 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(79236,0,4)],
   [(0,0,4),(33,0,8),(1431466,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(5139252,0,4)]]

theorem row121 : columns false boxMap group121 = rows121 := by
  exact eq_of_beq (by decide +kernel)

def rows122 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(6859842,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(59188,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(14874,0,4)]]

theorem row122 : columns false boxMap group122 = rows122 := by
  exact eq_of_beq (by decide +kernel)

def rows123 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(59188,0,4)],
   [(0,0,4),(33,0,8),(2212,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(686820,0,4)]]

theorem row123 : columns false boxMap group123 = rows123 := by
  exact eq_of_beq (by decide +kernel)

def rows124 : List Lin :=
  [[(0,0,4),(33,0,8),(5210026,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(5210012,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(5210068,0,4)]]

theorem row124 : columns false boxMap group124 = rows124 := by
  exact eq_of_beq (by decide +kernel)

def rows125 : List Lin :=
  [[(0,0,4),(33,0,8),(7008802,0,4)],
   [(0,0,8),(27,0,8)],
   [(0,0,4),(27,0,4),(91,0,4),(73748,0,4)]]

theorem row125 : columns false boxMap group125 = rows125 := by
  exact eq_of_beq (by decide +kernel)

def rows126 : List Lin :=
  [[(0,0,4),(27,0,8),(144742,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(136270,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(144788,0,4)]]

theorem row126 : columns false boxMap group126 = rows126 := by
  exact eq_of_beq (by decide +kernel)

def rows127 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(69958,0,4)],
   [(0,0,4),(27,0,4),(171,0,4),(144894,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(70708,0,4)]]

theorem row127 : columns false boxMap group127 = rows127 := by
  exact eq_of_beq (by decide +kernel)

def rows128 : List Lin :=
  [[(0,0,4),(27,0,8),(79222,0,4)],
   [(0,0,4),(27,0,4),(33,0,4),(59188,0,4)],
   [(0,0,4),(27,0,8),(87382,0,4)]]

theorem row128 : columns false boxMap group128 = rows128 := by
  exact eq_of_beq (by decide +kernel)

def rows129 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(5139238,0,4)],
   [(0,0,8),(33,0,8)],
   [(0,0,4),(33,0,4),(91,0,4),(73038,0,4)]]

theorem row129 : columns false boxMap group129 = rows129 := by
  exact eq_of_beq (by decide +kernel)

def rows130 : List Lin :=
  [[(0,0,4),(33,0,8),(72996,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(73038,0,4)],
   [(0,0,4),(33,0,4),(81,0,4),(60586,0,4)]]

theorem row130 : columns false boxMap group130 = rows130 := by
  exact eq_of_beq (by decide +kernel)

def rows131 : List Lin :=
  [[(0,0,4),(27,0,4),(33,0,4),(59188,0,4)],
   [(0,0,4),(33,0,4),(171,0,4),(5152084,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(5139252,0,4)]]

theorem row131 : columns false boxMap group131 = rows131 := by
  exact eq_of_beq (by decide +kernel)

def rows132 : List Lin :=
  [[(0,0,4),(33,0,4),(81,0,4),(60586,0,4)],
   [(0,0,4),(33,0,8),(59202,0,4)],
   [(0,0,4),(33,0,4),(91,0,4),(80836,0,4)]]

theorem row132 : columns false boxMap group132 = rows132 := by
  exact eq_of_beq (by decide +kernel)

def rows133 : List Lin :=
  [[(0,0,8),(91,0,8)],
   [(0,0,4),(91,0,8),(73820,0,4)],
   [(0,0,4),(91,0,8),(73804,0,4)]]

theorem row133 : columns false boxMap group133 = rows133 := by
  exact eq_of_beq (by decide +kernel)

def rows134 : List Lin :=
  [[(0,0,4),(81,0,4),(91,0,4),(73794,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(87438,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(136324,0,4)]]

theorem row134 : columns false boxMap group134 = rows134 := by
  exact eq_of_beq (by decide +kernel)

def rows135 : List Lin :=
  [[(0,0,4),(91,0,8),(8315118,0,4)],
   [(0,0,4),(27,0,4),(91,0,4),(136270,0,4)],
   [(0,0,8),(81,0,8)]]

theorem row135 : columns false boxMap group135 = rows135 := by
  exact eq_of_beq (by decide +kernel)

def rows136 : List Lin :=
  [[(0,0,4),(81,0,8),(8274394,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(69958,0,4)],
   [(0,0,4),(81,0,8),(163674,0,4)]]

theorem row136 : columns false boxMap group136 = rows136 := by
  exact eq_of_beq (by decide +kernel)

def rows137 : List Lin :=
  [[(0,0,4),(81,0,4),(171,0,4),(163764,0,4)],
   [(0,0,4),(27,0,4),(81,0,4),(69958,0,4)],
   [(0,0,4),(81,0,8),(70004,0,4)]]

theorem row137 : columns false boxMap group137 = rows137 := by
  exact eq_of_beq (by decide +kernel)

def rows138 : List Lin :=
  [[(0,0,4),(27,0,4),(81,0,4),(93332,0,4)],
   [(0,0,8),(91,0,8)],
   [(0,0,4),(91,0,8),(5177854,0,4)]]

theorem row138 : columns false boxMap group138 = rows138 := by
  exact eq_of_beq (by decide +kernel)

def rows139 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(70708,0,4)],
   [(0,0,4),(81,0,4),(91,0,4),(73794,0,4)],
   [(0,0,4),(91,0,4),(171,0,4),(6956622,0,4)]]

theorem row139 : columns false boxMap group139 = rows139 := by
  exact eq_of_beq (by decide +kernel)

def rows140 : List Lin :=
  [[(0,0,4),(27,0,4),(91,0,4),(73748,0,4)],
   [(0,0,8),(27,0,8)],
   [(0,0,4),(27,0,8),(675150,0,4)]]

theorem row140 : columns false boxMap group140 = rows140 := by
  exact eq_of_beq (by decide +kernel)

def rows141 : List Lin :=
  [[(0,0,8),(81,0,8)],
   [(0,0,4),(81,0,8),(60634,0,4)],
   [(0,0,8),(171,0,8)]]

theorem row141 : columns false boxMap group141 = rows141 := by
  exact eq_of_beq (by decide +kernel)

def rows142 : List Lin :=
  [[(0,0,4),(27,0,4),(171,0,4),(5152078,0,4)],
   [(0,0,8),(27,0,8)]]

theorem row142 : columns false boxMap group142 = rows142 := by
  exact eq_of_beq (by decide +kernel)

def deck := (((((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ (rows15 ++ rows16))))) ++ ((((rows17 ++ rows18) ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25)))) ++ (((rows26 ++ rows27) ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34)))))) ++ (((((rows35 ++ rows36) ++ (rows37 ++ rows38)) ++ ((rows39 ++ rows40) ++ (rows41 ++ (rows42 ++ rows43)))) ++ (((rows44 ++ rows45) ++ (rows46 ++ rows47)) ++ ((rows48 ++ rows49) ++ (rows50 ++ (rows51 ++ rows52))))) ++ ((((rows53 ++ rows54) ++ (rows55 ++ rows56)) ++ ((rows57 ++ rows58) ++ (rows59 ++ (rows60 ++ rows61)))) ++ (((rows62 ++ rows63) ++ (rows64 ++ rows65)) ++ ((rows66 ++ rows67) ++ (rows68 ++ (rows69 ++ rows70))))))) ++ ((((((rows71 ++ rows72) ++ (rows73 ++ rows74)) ++ ((rows75 ++ rows76) ++ (rows77 ++ (rows78 ++ rows79)))) ++ (((rows80 ++ rows81) ++ (rows82 ++ rows83)) ++ ((rows84 ++ rows85) ++ (rows86 ++ (rows87 ++ rows88))))) ++ ((((rows89 ++ rows90) ++ (rows91 ++ rows92)) ++ ((rows93 ++ rows94) ++ (rows95 ++ (rows96 ++ rows97)))) ++ (((rows98 ++ rows99) ++ (rows100 ++ rows101)) ++ ((rows102 ++ rows103) ++ (rows104 ++ (rows105 ++ rows106)))))) ++ (((((rows107 ++ rows108) ++ (rows109 ++ rows110)) ++ ((rows111 ++ rows112) ++ (rows113 ++ (rows114 ++ rows115)))) ++ (((rows116 ++ rows117) ++ (rows118 ++ rows119)) ++ ((rows120 ++ rows121) ++ (rows122 ++ (rows123 ++ rows124))))) ++ ((((rows125 ++ rows126) ++ (rows127 ++ rows128)) ++ ((rows129 ++ rows130) ++ (rows131 ++ (rows132 ++ rows133)))) ++ (((rows134 ++ rows135) ++ (rows136 ++ rows137)) ++ ((rows138 ++ rows139) ++ (rows140 ++ (rows141 ++ rows142))))))))

theorem deck_eq : columns false boxMap masks = deck := by
  simp only [masks,columns_append,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,row124,row125,row126,row127,row128,row129,row130,row131,row132,row133,row134,row135,row136,row137,row138,row139,row140,row141,row142,deck]

end Bilayer.Block.Twelve.Flat
