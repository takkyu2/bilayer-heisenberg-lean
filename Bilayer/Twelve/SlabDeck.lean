module

public import Bilayer.Twelve.SlabMasks

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.Slab

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

open Classical Finset Filter Topology
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel

def boxMapSites : Pin → Addr :=
  ![((-1,0),true),((-1,0),false),((-1,1),false),((-1,1),true),((0,0),false),((0,0),true),((0,1),true),((0,1),false),((1,0),true),((1,0),false),((1,1),false),((1,1),true)]

def boxMap : Chart Pin where
  atSite := boxMapSites
  apart := by unfold Function.Injective; decide +kernel
  close := by intro i; fin_cases i <;> norm_num [boxMapSites,Near,Pauli.Patch.Inside]

def rows0 : List Lin :=
  [[(0,0,32)],
   [(0,0,16),(3,0,16)],
   [(0,0,8),(3,0,16),(65526,0,8)],
   [(0,0,8),(3,0,8),(33,0,8),(53796,0,8)],
   [(0,0,8),(3,0,8),(35,0,8),(54454,0,8)]]

theorem row0 : columns true boxMap group0 = rows0 := by
  exact eq_of_beq (by decide +kernel)

def rows1 : List Lin :=
  [[(0,0,8),(3,0,8),(27,0,8),(65542,0,8)],
   [(0,0,8),(3,0,8),(25,0,8),(65540,0,8)],
   [(0,0,8),(3,0,8),(91,0,8),(65598,0,8)],
   [(0,0,8),(3,0,8),(89,0,8),(65596,0,8)],
   [(0,0,8),(3,0,8),(81,0,8),(65588,0,8)]]

theorem row1 : columns true boxMap group1 = rows1 := by
  exact eq_of_beq (by decide +kernel)

def rows2 : List Lin :=
  [[(0,0,8),(3,0,8),(83,0,8),(65590,0,8)],
   [(0,0,8),(3,0,16),(65526,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(65542,0,8)],
   [(0,0,8),(3,0,8),(25,0,8),(65540,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(1710,0,8)]]

theorem row2 : columns true boxMap group2 = rows2 := by
  exact eq_of_beq (by decide +kernel)

def rows3 : List Lin :=
  [[(0,0,8),(3,0,8),(25,0,8),(1708,0,8)],
   [(0,0,8),(3,0,8),(33,0,8),(1716,0,8)],
   [(0,0,8),(3,0,8),(35,0,8),(1718,0,8)],
   [(0,0,8),(3,0,16),(186054,0,8)],
   [(0,0,8),(3,0,8),(33,0,8),(114276,0,8)]]

theorem row3 : columns true boxMap group3 = rows3 := by
  exact eq_of_beq (by decide +kernel)

def rows4 : List Lin :=
  [[(0,0,8),(3,0,8),(35,0,8),(114278,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(114262,0,8)],
   [(0,0,8),(3,0,8),(25,0,8),(114260,0,8)],
   [(0,0,8),(3,0,16),(5923686,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(5923702,0,8)]]

theorem row4 : columns true boxMap group4 = rows4 := by
  exact eq_of_beq (by decide +kernel)

def rows5 : List Lin :=
  [[(0,0,8),(3,0,8),(25,0,8),(5923700,0,8)],
   [(0,0,8),(3,0,16),(8561526,0,8)],
   [(0,0,16),(27,0,16)],
   [(0,0,8),(27,0,16),(42078,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(42068,0,8)]]

theorem row5 : columns true boxMap group5 = rows5 := by
  exact eq_of_beq (by decide +kernel)

def rows6 : List Lin :=
  [[(0,0,8),(27,0,16),(42070,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(42086,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(42084,0,8)],
   [(0,0,8),(27,0,8),(83,0,8),(8534,0,8)],
   [(0,0,8),(27,0,8),(81,0,8),(8532,0,8)]]

theorem row6 : columns true boxMap group6 = rows6 := by
  exact eq_of_beq (by decide +kernel)

def rows7 : List Lin :=
  [[(0,0,8),(27,0,8),(89,0,8),(8540,0,8)],
   [(0,0,8),(27,0,8),(91,0,8),(8542,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(65542,0,8)],
   [(0,0,8),(27,0,16),(144742,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(143668,0,8)]]

theorem row7 : columns true boxMap group7 = rows7 := by
  exact eq_of_beq (by decide +kernel)

def rows8 : List Lin :=
  [[(0,0,8),(27,0,16),(79222,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(79220,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(79236,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(79238,0,8)],
   [(0,0,8),(27,0,16),(181222,0,8)]]

theorem row8 : columns true boxMap group8 = rows8 := by
  exact eq_of_beq (by decide +kernel)

def rows9 : List Lin :=
  [[(0,0,8),(25,0,8),(27,0,8),(103076,0,8)],
   [(0,0,8),(27,0,16),(103078,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(103094,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(103092,0,8)],
   [(0,0,8),(27,0,16),(8528470,0,8)]]

theorem row9 : columns true boxMap group9 = rows9 := by
  exact eq_of_beq (by decide +kernel)

def rows10 : List Lin :=
  [[(0,0,8),(25,0,8),(27,0,8),(7809172,0,8)],
   [(0,0,8),(27,0,16),(7817078,0,8)],
   [(0,0,16),(25,0,16)],
   [(0,0,8),(25,0,16),(57826,0,8)],
   [(0,0,8),(25,0,16),(57818,0,8)]]

theorem row10 : columns true boxMap group10 = rows10 := by
  exact eq_of_beq (by decide +kernel)

def rows11 : List Lin :=
  [[(0,0,8),(25,0,8),(27,0,8),(42068,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(54468,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(57834,0,8)],
   [(0,0,8),(25,0,8),(83,0,8),(13532,0,8)],
   [(0,0,8),(25,0,8),(81,0,8),(13530,0,8)]]

theorem row11 : columns true boxMap group11 = rows11 := by
  exact eq_of_beq (by decide +kernel)

def rows12 : List Lin :=
  [[(0,0,8),(25,0,8),(89,0,8),(13538,0,8)],
   [(0,0,8),(25,0,8),(91,0,8),(13540,0,8)],
   [(0,0,8),(3,0,8),(25,0,8),(65540,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(143668,0,8)],
   [(0,0,8),(25,0,16),(182426,0,8)]]

theorem row12 : columns true boxMap group12 = rows12 := by
  exact eq_of_beq (by decide +kernel)

def rows13 : List Lin :=
  [[(0,0,8),(25,0,8),(27,0,8),(103988,0,8)],
   [(0,0,8),(25,0,16),(103986,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(104002,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(104004,0,8)],
   [(0,0,8),(25,0,16),(143666,0,8)]]

theorem row13 : columns true boxMap group13 = rows13 := by
  exact eq_of_beq (by decide +kernel)

def rows14 : List Lin :=
  [[(0,0,8),(25,0,16),(78426,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(78428,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(78444,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(78442,0,8)],
   [(0,0,8),(25,0,16),(7809170,0,8)]]

theorem row14 : columns true boxMap group14 = rows14 := by
  exact eq_of_beq (by decide +kernel)

def rows15 : List Lin :=
  [[(0,0,8),(25,0,16),(8536730,0,8)],
   [(0,0,16),(27,0,16)],
   [(0,0,8),(27,0,16),(42078,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(42086,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(42084,0,8)]]

theorem row15 : columns true boxMap group15 = rows15 := by
  exact eq_of_beq (by decide +kernel)

def rows16 : List Lin :=
  [[(0,0,8),(27,0,8),(83,0,8),(42134,0,8)],
   [(0,0,8),(27,0,8),(81,0,8),(42132,0,8)],
   [(0,0,8),(27,0,8),(89,0,8),(42140,0,8)],
   [(0,0,8),(27,0,8),(91,0,8),(42142,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(42086,0,8)]]

theorem row16 : columns true boxMap group16 = rows16 := by
  exact eq_of_beq (by decide +kernel)

def rows17 : List Lin :=
  [[(0,0,8),(27,0,16),(144742,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(143668,0,8)],
   [(0,0,8),(27,0,8),(91,0,8),(136270,0,8)],
   [(0,0,8),(27,0,8),(89,0,8),(135228,0,8)],
   [(0,0,8),(27,0,8),(81,0,8),(144788,0,8)]]

theorem row17 : columns true boxMap group17 = rows17 := by
  exact eq_of_beq (by decide +kernel)

def rows18 : List Lin :=
  [[(0,0,8),(27,0,8),(83,0,8),(144790,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(42084,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(143668,0,8)],
   [(0,0,8),(27,0,16),(181222,0,8)],
   [(0,0,8),(27,0,8),(89,0,8),(172900,0,8)]]

theorem row18 : columns true boxMap group18 = rows18 := by
  exact eq_of_beq (by decide +kernel)

def rows19 : List Lin :=
  [[(0,0,8),(27,0,8),(91,0,8),(171726,0,8)],
   [(0,0,8),(27,0,8),(83,0,8),(181270,0,8)],
   [(0,0,8),(27,0,8),(81,0,8),(181268,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(42068,0,8)],
   [(0,0,8),(27,0,16),(42070,0,8)]]

theorem row19 : columns true boxMap group19 = rows19 := by
  exact eq_of_beq (by decide +kernel)

def rows20 : List Lin :=
  [[(0,0,8),(25,0,8),(27,0,8),(604,0,8)],
   [(0,0,8),(27,0,16),(606,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(648,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(612,0,8)],
   [(0,0,8),(3,0,8),(27,0,8),(65542,0,8)]]

theorem row20 : columns true boxMap group20 = rows20 := by
  exact eq_of_beq (by decide +kernel)

def rows21 : List Lin :=
  [[(0,0,8),(27,0,8),(33,0,8),(59188,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(58502,0,8)],
   [(0,0,8),(27,0,16),(87382,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(87380,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(43238,0,8)]]

theorem row21 : columns true boxMap group21 = rows21 := by
  exact eq_of_beq (by decide +kernel)

def rows22 : List Lin :=
  [[(0,0,8),(27,0,8),(33,0,8),(42652,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(86548,0,8)],
   [(0,0,8),(27,0,16),(112358,0,8)],
   [(0,0,16),(25,0,16)],
   [(0,0,8),(25,0,16),(57826,0,8)]]

theorem row22 : columns true boxMap group22 = rows22 := by
  exact eq_of_beq (by decide +kernel)

def rows23 : List Lin :=
  [[(0,0,8),(25,0,8),(35,0,8),(54468,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(57834,0,8)],
   [(0,0,8),(25,0,8),(83,0,8),(57884,0,8)],
   [(0,0,8),(25,0,8),(81,0,8),(57882,0,8)],
   [(0,0,8),(25,0,8),(89,0,8),(57890,0,8)]]

theorem row23 : columns true boxMap group23 = rows23 := by
  exact eq_of_beq (by decide +kernel)

def rows24 : List Lin :=
  [[(0,0,8),(25,0,8),(91,0,8),(57892,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(57834,0,8)],
   [(0,0,8),(25,0,16),(182426,0,8)],
   [(0,0,8),(25,0,8),(91,0,8),(171724,0,8)],
   [(0,0,8),(25,0,8),(89,0,8),(172898,0,8)]]

theorem row24 : columns true boxMap group24 = rows24 := by
  exact eq_of_beq (by decide +kernel)

def rows25 : List Lin :=
  [[(0,0,8),(25,0,8),(81,0,8),(182474,0,8)],
   [(0,0,8),(25,0,8),(83,0,8),(182476,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(54468,0,8)],
   [(0,0,8),(25,0,16),(143666,0,8)],
   [(0,0,8),(25,0,8),(89,0,8),(135226,0,8)]]

theorem row25 : columns true boxMap group25 = rows25 := by
  exact eq_of_beq (by decide +kernel)

def rows26 : List Lin :=
  [[(0,0,8),(25,0,8),(91,0,8),(136268,0,8)],
   [(0,0,8),(25,0,8),(83,0,8),(143716,0,8)],
   [(0,0,8),(25,0,8),(81,0,8),(143714,0,8)],
   [(0,0,8),(25,0,8),(27,0,8),(42068,0,8)],
   [(0,0,8),(25,0,16),(57818,0,8)]]

theorem row26 : columns true boxMap group26 = rows26 := by
  exact eq_of_beq (by decide +kernel)

def rows27 : List Lin :=
  [[(0,0,8),(25,0,16),(1378,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(1386,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(1388,0,8)],
   [(0,0,8),(3,0,8),(25,0,8),(65540,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(42650,0,8)]]

theorem row27 : columns true boxMap group27 = rows27 := by
  exact eq_of_beq (by decide +kernel)

def rows28 : List Lin :=
  [[(0,0,8),(25,0,8),(35,0,8),(43236,0,8)],
   [(0,0,8),(25,0,16),(86546,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(58500,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(59186,0,8)],
   [(0,0,8),(25,0,16),(113306,0,8)]]

theorem row28 : columns true boxMap group28 = rows28 := by
  exact eq_of_beq (by decide +kernel)

def rows29 : List Lin :=
  [[(0,0,16),(33,0,16)],
   [(0,0,8),(33,0,16),(168234,0,8)],
   [(0,0,8),(33,0,8),(83,0,8),(168284,0,8)],
   [(0,0,8),(33,0,8),(81,0,8),(168282,0,8)],
   [(0,0,8),(33,0,8),(89,0,8),(168290,0,8)]]

theorem row29 : columns true boxMap group29 = rows29 := by
  exact eq_of_beq (by decide +kernel)

def rows30 : List Lin :=
  [[(0,0,8),(33,0,8),(91,0,8),(168292,0,8)],
   [(0,0,8),(33,0,16),(72996,0,8)],
   [(0,0,8),(33,0,8),(35,0,8),(53828,0,8)],
   [(0,0,8),(33,0,8),(91,0,8),(73038,0,8)],
   [(0,0,8),(33,0,8),(89,0,8),(73036,0,8)]]

theorem row30 : columns true boxMap group30 = rows30 := by
  exact eq_of_beq (by decide +kernel)

def rows31 : List Lin :=
  [[(0,0,8),(33,0,8),(81,0,8),(60586,0,8)],
   [(0,0,8),(33,0,8),(83,0,8),(59892,0,8)],
   [(0,0,8),(33,0,8),(35,0,8),(53828,0,8)],
   [(0,0,8),(33,0,16),(53826,0,8)],
   [(0,0,8),(33,0,8),(89,0,8),(53866,0,8)]]

theorem row31 : columns true boxMap group31 = rows31 := by
  exact eq_of_beq (by decide +kernel)

def rows32 : List Lin :=
  [[(0,0,8),(33,0,8),(91,0,8),(53868,0,8)],
   [(0,0,8),(33,0,8),(83,0,8),(44436,0,8)],
   [(0,0,8),(33,0,8),(81,0,8),(43842,0,8)],
   [(0,0,8),(3,0,8),(33,0,8),(53796,0,8)],
   [(0,0,8),(25,0,8),(33,0,8),(57834,0,8)]]

theorem row32 : columns true boxMap group32 = rows32 := by
  exact eq_of_beq (by decide +kernel)

def rows33 : List Lin :=
  [[(0,0,8),(33,0,16),(59202,0,8)],
   [(0,0,8),(33,0,8),(35,0,8),(58516,0,8)],
   [(0,0,8),(27,0,8),(33,0,8),(42084,0,8)],
   [(0,0,8),(33,0,8),(35,0,8),(42668,0,8)],
   [(0,0,8),(33,0,16),(42666,0,8)]]

theorem row33 : columns true boxMap group33 = rows33 := by
  exact eq_of_beq (by decide +kernel)

def rows34 : List Lin :=
  [[(0,0,8),(33,0,8),(35,0,8),(77652,0,8)],
   [(0,0,8),(33,0,16),(102186,0,8)],
   [(0,0,16),(35,0,16)],
   [(0,0,8),(35,0,16),(132134,0,8)],
   [(0,0,8),(35,0,8),(83,0,8),(132182,0,8)]]

theorem row34 : columns true boxMap group34 = rows34 := by
  exact eq_of_beq (by decide +kernel)

def rows35 : List Lin :=
  [[(0,0,8),(35,0,8),(81,0,8),(132180,0,8)],
   [(0,0,8),(35,0,8),(89,0,8),(132188,0,8)],
   [(0,0,8),(35,0,8),(91,0,8),(132190,0,8)],
   [(0,0,8),(35,0,16),(54486,0,8)],
   [(0,0,8),(35,0,8),(91,0,8),(54542,0,8)]]

theorem row35 : columns true boxMap group35 = rows35 := by
  exact eq_of_beq (by decide +kernel)

def rows36 : List Lin :=
  [[(0,0,8),(35,0,8),(89,0,8),(54540,0,8)],
   [(0,0,8),(35,0,8),(81,0,8),(43844,0,8)],
   [(0,0,8),(35,0,8),(83,0,8),(44438,0,8)],
   [(0,0,8),(35,0,16),(54486,0,8)],
   [(0,0,8),(35,0,8),(89,0,8),(54524,0,8)]]

theorem row36 : columns true boxMap group36 = rows36 := by
  exact eq_of_beq (by decide +kernel)

def rows37 : List Lin :=
  [[(0,0,8),(35,0,8),(91,0,8),(54526,0,8)],
   [(0,0,8),(35,0,8),(83,0,8),(54518,0,8)],
   [(0,0,8),(35,0,8),(81,0,8),(54516,0,8)],
   [(0,0,8),(3,0,8),(35,0,8),(54454,0,8)],
   [(0,0,8),(27,0,8),(35,0,8),(42086,0,8)]]

theorem row37 : columns true boxMap group37 = rows37 := by
  exact eq_of_beq (by decide +kernel)

def rows38 : List Lin :=
  [[(0,0,8),(35,0,16),(43254,0,8)],
   [(0,0,8),(25,0,8),(35,0,8),(54468,0,8)],
   [(0,0,8),(35,0,16),(58518,0,8)],
   [(0,0,8),(35,0,16),(77654,0,8)],
   [(0,0,16),(81,0,16)]]

theorem row38 : columns true boxMap group38 = rows38 := by
  exact eq_of_beq (by decide +kernel)

def rows39 : List Lin :=
  [[(0,0,8),(81,0,16),(5658330,0,8)],
   [(0,0,8),(81,0,8),(89,0,8),(5658338,0,8)],
   [(0,0,8),(81,0,8),(91,0,8),(5658340,0,8)],
   [(0,0,8),(81,0,16),(8274394,0,8)],
   [(0,0,8),(81,0,8),(83,0,8),(7558356,0,8)]]

theorem row39 : columns true boxMap group39 = rows39 := by
  exact eq_of_beq (by decide +kernel)

def rows40 : List Lin :=
  [[(0,0,8),(81,0,16),(7558354,0,8)],
   [(0,0,8),(3,0,8),(81,0,8),(51204,0,8)],
   [(0,0,8),(27,0,8),(81,0,8),(69958,0,8)],
   [(0,0,8),(25,0,8),(81,0,8),(69956,0,8)],
   [(0,0,8),(25,0,8),(81,0,8),(51218,0,8)]]

theorem row40 : columns true boxMap group40 = rows40 := by
  exact eq_of_beq (by decide +kernel)

def rows41 : List Lin :=
  [[(0,0,8),(27,0,8),(81,0,8),(51220,0,8)],
   [(0,0,8),(3,0,8),(81,0,8),(163596,0,8)],
   [(0,0,16),(83,0,16)],
   [(0,0,8),(83,0,16),(5126486,0,8)],
   [(0,0,8),(83,0,8),(89,0,8),(5126492,0,8)]]

theorem row41 : columns true boxMap group41 = rows41 := by
  exact eq_of_beq (by decide +kernel)

def rows42 : List Lin :=
  [[(0,0,8),(83,0,8),(91,0,8),(5126494,0,8)],
   [(0,0,8),(83,0,16),(7566134,0,8)],
   [(0,0,8),(83,0,16),(8266262,0,8)],
   [(0,0,8),(3,0,8),(83,0,8),(51846,0,8)],
   [(0,0,8),(27,0,8),(83,0,8),(51862,0,8)]]

theorem row42 : columns true boxMap group42 = rows42 := by
  exact eq_of_beq (by decide +kernel)

def rows43 : List Lin :=
  [[(0,0,8),(25,0,8),(83,0,8),(51860,0,8)],
   [(0,0,8),(3,0,8),(83,0,8),(164742,0,8)],
   [(0,0,16),(91,0,16)],
   [(0,0,8),(91,0,16),(7504030,0,8)],
   [(0,0,8),(91,0,16),(5177854,0,8)]]

theorem row43 : columns true boxMap group43 = rows43 := by
  exact eq_of_beq (by decide +kernel)

def rows44 : List Lin :=
  [[(0,0,8),(89,0,8),(91,0,8),(5171420,0,8)],
   [(0,0,8),(91,0,16),(5705534,0,8)],
   [(0,0,8),(3,0,8),(91,0,8),(55782,0,8)],
   [(0,0,8),(27,0,8),(91,0,8),(73748,0,8)],
   [(0,0,8),(25,0,8),(91,0,8),(55796,0,8)]]

theorem row44 : columns true boxMap group44 = rows44 := by
  exact eq_of_beq (by decide +kernel)

def rows45 : List Lin :=
  [[(0,0,8),(27,0,8),(91,0,8),(55798,0,8)],
   [(0,0,16),(89,0,16)],
   [(0,0,8),(89,0,16),(8209442,0,8)],
   [(0,0,8),(89,0,16),(5712290,0,8)],
   [(0,0,8),(89,0,16),(5171418,0,8)]]

theorem row45 : columns true boxMap group45 = rows45 := by
  exact eq_of_beq (by decide +kernel)

def rows46 : List Lin :=
  [[(0,0,8),(3,0,8),(89,0,8),(55116,0,8)],
   [(0,0,8),(27,0,8),(89,0,8),(55132,0,8)],
   [(0,0,8),(25,0,8),(89,0,8),(74516,0,8)],
   [(0,0,8),(25,0,8),(89,0,8),(55130,0,8)],
   [(0,0,16),(3,0,16)]]

theorem row46 : columns true boxMap group46 = rows46 := by
  exact eq_of_beq (by decide +kernel)

def rows47 : List Lin :=
  [[(0,0,8),(3,0,16),(65526,0,8)],
   [(0,0,16),(27,0,16)],
   [(0,0,8),(27,0,16),(42078,0,8)],
   [(0,0,16),(25,0,16)],
   [(0,0,8),(25,0,16),(57826,0,8)]]

theorem row47 : columns true boxMap group47 = rows47 := by
  exact eq_of_beq (by decide +kernel)

def deck := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46 ++ rows47

theorem deck_eq : columns true boxMap masks = deck := by
  simp only [masks,columns_append,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,deck]

end Bilayer.Block.Twelve.Slab
