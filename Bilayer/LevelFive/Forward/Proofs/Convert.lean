module

public import Bilayer.Contour.Column.Retag
public import Bilayer.Contour.Forward.Rows
public import Bilayer.LevelFive.Forward.Rows

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def address (e : Row) : ℕ :=
  e.2.foldl (fun k p => 16777216 * k + p.1 * 4096 + p.2) 0

def at4644864 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625321501436064 then 2301696 else (if Nat.ble k 621912466539554849 then (if Nat.ble k 604183942127827105 then (if Nat.ble k 603906797585176672 then (if Nat.ble k 603629790381607073 then 2301696 else (if Nat.ble k 603629791505426594 then 2301696 else (if Nat.ble k 603906728848922658 then (if Nat.ble k 603629791505684705 then 2301696 else 2270592) else 2270592))) else (if Nat.ble k 604179612800264226 then (if Nat.ble k 604179475361302560 then (if Nat.ble k 603906866287880287 then 2270592 else 2301696) else 2301696) else 2301696)) else 2301696) else 2301696))

def at5577984 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069714847779 then 2737152 else (if Nat.ble k 603898136750069794 then (if Nat.ble k 585896866882390241 then (if Nat.ble k 585888069714851874 then 2737152 else (if Nat.ble k 585888138434328611 then 2737152 else 2768256)) else (if Nat.ble k 585896866882398433 then 2768256 else 2737152)) else 2737152))

def at9745921 (k : ℕ) : ℤ :=
  (if Nat.ble k 604188341247813727 then (if Nat.ble k 603348245661751457 then -4852224 else -4821120) else -4852224)

def at11529216 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892537555093664 then (if Nat.ble k 585888069698848929 then (if Nat.ble k 585888001012402273 then (if Nat.ble k 585887998848141473 then 5723136 else (if Nat.ble k 585887999904847970 then 5723136 else (if Nat.ble k 585887999904848033 then 5723136 else 5660928))) else (if Nat.ble k 585888067584403552 then (if Nat.ble k 585888001012410465 then 5660928 else 5723136) else 5723136)) else (if Nat.ble k 585888138417801313 then (if Nat.ble k 585888070788589602 then 5723136 else (if Nat.ble k 585888070789105824 then 5723136 else (if Nat.ble k 585888070789114018 then 5723136 else 5660928))) else (if Nat.ble k 585892399059441826 then (if Nat.ble k 585888138417809505 then 5660928 else 5723136) else 5723136))) else 5723136)

def at21067777 (k : ℕ) : ℤ :=
  (if Nat.ble k 585896797105690785 then -10450944 else -10482048)

def at22228993 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625391294642338 then (if Nat.ble k 585888068624578656 then (if Nat.ble k 550140815335364705 then -11010816 else (if Nat.ble k 585047904302012513 then -11010816 else (if Nat.ble k 585048042831738976 then -11010816 else -11073024))) else (if Nat.ble k 585892536514914465 then -11073024 else -11010816)) else -11010816)

def at23431681 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892331363104865 then (if Nat.ble k 585892261586405473 then -11632896 else -11664000) else (if Nat.ble k 585892536481106018 then -11632896 else -11664000))

def at24738049 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902397390919713 then (if Nat.ble k 603898067996776481 then (if Nat.ble k 603893600190076961 then -12317184 else (if Nat.ble k 603893671057041313 then -12317184 else -12286080)) else -12286080) else (if Nat.ble k 603906867345361059 then -12286080 else (if Nat.ble k 603906867345373409 then -12286080 else -12317184)))

def at26044417 (k : ℕ) : ℤ :=
  (if Nat.ble k 604183942127818977 then (if Nat.ble k 603616594127886434 then (if Nat.ble k 585896865825175714 then (if Nat.ble k 567878068195432609 then -12939264 else (if Nat.ble k 585892605251164259 then -12970368 else -12939264)) else -12939264) else -12939264) else -12939264)

def at27164161 (k : ℕ) : ℤ :=
  (if Nat.ble k 585883740388067362 then (if Nat.ble k 585883602949113952 then (if Nat.ble k 585883533122074721 then -13530240 else (if Nat.ble k 585883533139114081 then -13530240 else (if Nat.ble k 585883602949113890 then -13530240 else -13499136))) else -13530240) else (if Nat.ble k 603898000384854050 then (if Nat.ble k 585883808067106913 then (if Nat.ble k 585883740388075618 then -13499136 else -13530240) else -13530240) else -13530240))

def at27350785 (k : ℕ) : ℤ :=
  (if Nat.ble k 603898137857366050 then (if Nat.ble k 603898069104072735 then (if Nat.ble k 603898000351299617 then -13592448 else -13623552) else (if Nat.ble k 603898069104072739 then -13623552 else (if Nat.ble k 603898069121112099 then -13623552 else -13592448))) else (if Nat.ble k 603906866288146658 then (if Nat.ble k 603906866237802721 then -13623552 else -13592448) else -13623552))

def at27537409 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069748922466 then -13685760 else -13716864)

def at28283905 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902469298329634 then (if Nat.ble k 603902400562071585 then (if Nat.ble k 603898069087557728 then -14090112 else (if Nat.ble k 603898069121112162 then -14090112 else -14059008)) else -14059008) else (if Nat.ble k 603902538034583586 then -14059008 else (if Nat.ble k 603902538034583650 then -14059008 else -14090112)))

def at29403649 (k : ℕ) : ℤ :=
  (if Nat.ble k 603906659038918750 then (if Nat.ble k 585892399075956834 then -14618880 else (if Nat.ble k 585892536447797345 then -14618880 else -14649984)) else -14649984)

def at30523393 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902398381033505 then (if Nat.ble k 585888000995367073 then -15209856 else (if Nat.ble k 585888070788589665 then -15209856 else -15178752)) else -15178752)

def at31021057 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892330339698785 then (if Nat.ble k 585883670578333793 then -15458688 else (if Nat.ble k 585883670611892322 then -15458688 else -15427584)) else -15427584)

def at31456513 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902467150850209 then (if Nat.ble k 603893737629296673 then -15676416 else -15645312) else (if Nat.ble k 603902468241365153 then -15645312 else -15676416))

def at54452737 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069698590882 then (if Nat.ble k 585887999938926690 then -27122688 else -27060480) else (if Nat.ble k 585888069732145312 then -27060480 else -27122688))

def piece0 (i : ℕ) : ℤ :=
  (if Nat.ble i 248833 then (if Nat.ble i 145152 then (if Nat.ble i 124416 then (if Nat.ble i 41472 then -31104 else 62208) else (if Nat.ble i 124417 then -62208 else 62208)) else (if Nat.ble i 186625 then (if Nat.ble i 186624 then 93312 else -93312) else (if Nat.ble i 248832 then 124416 else -124416))) else (if Nat.ble i 373248 then (if Nat.ble i 311040 then (if Nat.ble i 269569 then -124416 else 155520) else (if Nat.ble i 331777 then -217728 else 186624)) else (if Nat.ble i 497664 then (if Nat.ble i 373249 then -186624 else 248832) else (if Nat.ble i 497665 then -248832 else 279936))))

def piece16 (i : ℕ) : ℤ :=
  (if Nat.ble i 808705 then (if Nat.ble i 746496 then (if Nat.ble i 622080 then (if Nat.ble i 559873 then -279936 else 311040) else (if Nat.ble i 622081 then -311040 else 373248)) else (if Nat.ble i 767233 then -373248 else (if Nat.ble i 808704 then 404352 else -404352))) else (if Nat.ble i 995328 then (if Nat.ble i 933120 then (if Nat.ble i 870913 then -435456 else 466560) else (if Nat.ble i 974593 then -497664 else 497664)) else (if Nat.ble i 1119744 then (if Nat.ble i 995329 then -497664 else 559872) else (if Nat.ble i 1119745 then -559872 else 622080))))

def piece32 (i : ℕ) : ℤ :=
  (if Nat.ble i 1492993 then (if Nat.ble i 1368576 then (if Nat.ble i 1306368 then (if Nat.ble i 1244161 then -622080 else 653184) else (if Nat.ble i 1306369 then -653184 else 684288)) else (if Nat.ble i 1396224 then (if Nat.ble i 1368577 then -684288 else 93312) else (if Nat.ble i 1492992 then 746496 else -746496))) else (if Nat.ble i 1679616 then (if Nat.ble i 1617409 then (if Nat.ble i 1617408 then 808704 else -808704) else (if Nat.ble i 1658880 then 808704 else 839808)) else (if Nat.ble i 1741824 then (if Nat.ble i 1679617 then -839808 else 870912) else (if Nat.ble i 1741825 then -870912 else 902016))))

def piece48 (i : ℕ) : ℤ :=
  (if Nat.ble i 2032128 then (if Nat.ble i 1928449 then (if Nat.ble i 1866240 then (if Nat.ble i 1804033 then -902016 else 933120) else (if Nat.ble i 1866241 then -933120 else -964224)) else (if Nat.ble i 1990656 then (if Nat.ble i 1949185 then -1026432 else 995328) else (if Nat.ble i 1990657 then -995328 else 964224))) else (if Nat.ble i 2239488 then (if Nat.ble i 2115073 then (if Nat.ble i 2115072 then 1057536 else -1057536) else (if Nat.ble i 2177281 then -1088640 else 1119744)) else (if Nat.ble i 2301697 then (if Nat.ble i 2239489 then -1119744 else -1150848) else (if Nat.ble i 2363904 then 1181952 else -1181952))))

def piece64 (i : ℕ) : ℤ :=
  (if Nat.ble i 2654208 then (if Nat.ble i 2488321 then (if Nat.ble i 2426113 then (if Nat.ble i 2405376 then 1181952 else -1213056) else (if Nat.ble i 2488320 then 1244160 else -1244160)) else (if Nat.ble i 2612736 then (if Nat.ble i 2550529 then -1275264 else 1306368) else (if Nat.ble i 2612737 then -1306368 else 1306368))) else (if Nat.ble i 2799360 then (if Nat.ble i 2737153 then (if Nat.ble i 2737152 then 1368576 else -1368576) else (if Nat.ble i 2757889 then -1368576 else 1399680)) else (if Nat.ble i 2820096 then (if Nat.ble i 2799361 then -1399680 else 1399680) else (if Nat.ble i 2820097 then -1430784 else 1368576))))

def piece80 (i : ℕ) : ℤ :=
  (if Nat.ble i 3110401 then (if Nat.ble i 2965249 then (if Nat.ble i 2861569 then (if Nat.ble i 2861568 then 1430784 else -1430784) else (if Nat.ble i 2944513 then -1461888 else -1430784)) else (if Nat.ble i 2985985 then (if Nat.ble i 2985984 then 1492992 else -1492992) else (if Nat.ble i 3110400 then 1555200 else -1555200))) else (if Nat.ble i 3234816 then (if Nat.ble i 3172608 then (if Nat.ble i 3151872 then 1555200 else 1586304) else (if Nat.ble i 3172609 then -1586304 else 1617408)) else (if Nat.ble i 3359232 then (if Nat.ble i 3234817 then -1617408 else 1679616) else (if Nat.ble i 3359233 then -1679616 else 1741824))))

def piece96 (i : ℕ) : ℤ :=
  (if Nat.ble i 3753217 then (if Nat.ble i 3608065 then (if Nat.ble i 3545857 then (if Nat.ble i 3483649 then -1741824 else -1772928) else (if Nat.ble i 3608064 then 1804032 else -1804032)) else (if Nat.ble i 3732480 then (if Nat.ble i 3649536 then 1804032 else 1866240) else -1866240)) else (if Nat.ble i 3856897 then (if Nat.ble i 3794689 then (if Nat.ble i 3794688 then 1897344 else -1897344) else -1928448) else (if Nat.ble i 3939841 then (if Nat.ble i 3939840 then 1959552 else -1959552) else (if Nat.ble i 3981312 then 1990656 else -1990656))))

def piece112 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 4354561 then (if Nat.ble i 4147201 then (if Nat.ble i 4043521 then (if Nat.ble i 4022784 then 1959552 else -2021760) else (if Nat.ble i 4105728 then 2052864 else -2021760)) else (if Nat.ble i 4230145 then (if Nat.ble i 4167937 then -2083968 else -2115072) else (if Nat.ble i 4292353 then -2146176 else -2177280))) else (if Nat.ble i 4644864 then (if Nat.ble i 4541185 then (if Nat.ble i 4478977 then -2239488 else -2270592) else (if Nat.ble i 4603392 then 2301696 else (at4644864 (address e)))) else (if Nat.ble i 4665601 then (if Nat.ble i 4665600 then 2332800 else -2332800) else (if Nat.ble i 4769281 then -2332800 else 2426112))))

def piece128 (i : ℕ) : ℤ :=
  (if Nat.ble i 5038849 then (if Nat.ble i 4955905 then (if Nat.ble i 4914433 then (if Nat.ble i 4852225 then -2426112 else -2457216) else (if Nat.ble i 4935169 then -2457216 else -2426112)) else (if Nat.ble i 4976641 then (if Nat.ble i 4976640 then 2488320 else -2488320) else (if Nat.ble i 5038848 then 2519424 else -2519424))) else (if Nat.ble i 5225473 then (if Nat.ble i 5101057 then (if Nat.ble i 5101056 then 2550528 else -2550528) else (if Nat.ble i 5225472 then 2612736 else -2612736)) else (if Nat.ble i 5308416 then (if Nat.ble i 5287681 then -2643840 else 2612736) else (if Nat.ble i 5349889 then -2674944 else -2643840))))

def piece144 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 5640192 then (if Nat.ble i 5557248 then (if Nat.ble i 5474304 then (if Nat.ble i 5412097 then -2706048 else 2737152) else (if Nat.ble i 5474305 then -2737152 else 2737152)) else (if Nat.ble i 5598720 then (if Nat.ble i 5577984 then (at5577984 (address e)) else 2799360) else (if Nat.ble i 5598721 then -2799360 else 2799360))) else (if Nat.ble i 5757697 then (if Nat.ble i 5723137 then (if Nat.ble i 5723136 then 2861568 else -2861568) else (if Nat.ble i 5743872 then 2830464 else -3390336)) else (if Nat.ble i 5806080 then (if Nat.ble i 5785345 then -2892672 else 2892672) else (if Nat.ble i 5847553 then -2923776 else -2954880))))

def piece160 (i : ℕ) : ℤ :=
  (if Nat.ble i 6158593 then (if Nat.ble i 6013440 then (if Nat.ble i 5951232 then (if Nat.ble i 5930497 then -2954880 else 2923776) else (if Nat.ble i 5971969 then -2985984 else 2954880)) else (if Nat.ble i 6137857 then (if Nat.ble i 6137856 then 3017088 else -3017088) else (if Nat.ble i 6158592 then 3079296 else -3079296))) else (if Nat.ble i 6345216 then (if Nat.ble i 6220800 then (if Nat.ble i 6200064 then 3048192 else 3110400) else (if Nat.ble i 6220801 then -3110400 else 3172608)) else (if Nat.ble i 6469632 then (if Nat.ble i 6345217 then -3172608 else 3234816) else (if Nat.ble i 6469633 then -3234816 else 3203712))))

def piece176 (i : ℕ) : ℤ :=
  (if Nat.ble i 6842880 then (if Nat.ble i 6656257 then (if Nat.ble i 6552576 then (if Nat.ble i 6531841 then -3265920 else 3234816) else (if Nat.ble i 6656256 then 3328128 else -3328128)) else (if Nat.ble i 6718465 then (if Nat.ble i 6718464 then 3359232 else -3359232) else (if Nat.ble i 6759937 then -3328128 else 3421440))) else (if Nat.ble i 6946560 then (if Nat.ble i 6905089 then (if Nat.ble i 6842881 then -3421440 else -3452544) else (if Nat.ble i 6925824 then 3452544 else 3421440)) else (if Nat.ble i 6967297 then (if Nat.ble i 6967296 then 3483648 else -3483648) else (if Nat.ble i 7008768 then 3452544 else -3483648))))

def piece192 (i : ℕ) : ℤ :=
  (if Nat.ble i 7464961 then (if Nat.ble i 7278337 then (if Nat.ble i 7091713 then (if Nat.ble i 7070976 then 3483648 else -3545856) else (if Nat.ble i 7153920 then 3576960 else -3639168)) else (if Nat.ble i 7382017 then (if Nat.ble i 7299072 then 3608064 else -3639168) else (if Nat.ble i 7464960 then 3732480 else -3732480))) else (if Nat.ble i 7713792 then (if Nat.ble i 7630848 then (if Nat.ble i 7527169 then -3763584 else 3763584) else (if Nat.ble i 7693056 then 3794688 else 3856896)) else (if Nat.ble i 7776001 then (if Nat.ble i 7713793 then -3856896 else -3888000) else (if Nat.ble i 7900417 then -3950208 else -3981312))))

def piece208 (i : ℕ) : ℤ :=
  (if Nat.ble i 8315137 then (if Nat.ble i 8149249 then (if Nat.ble i 8087040 then (if Nat.ble i 8004096 then 3950208 else 4043520) else (if Nat.ble i 8087041 then -4043520 else -4074624)) else (if Nat.ble i 8211457 then (if Nat.ble i 8190720 then 4043520 else -4105728) else (if Nat.ble i 8294400 then 4105728 else -4105728))) else (if Nat.ble i 8522496 then (if Nat.ble i 8398080 then (if Nat.ble i 8335873 then -4167936 else 4199040) else (if Nat.ble i 8460289 then -4230144 else 4261248)) else (if Nat.ble i 8543232 then (if Nat.ble i 8522497 then -4261248 else 4230144) else (if Nat.ble i 8543233 then -4230144 else -4292352))))

def piece224 (i : ℕ) : ℤ :=
  (if Nat.ble i 9020160 then (if Nat.ble i 8771329 then (if Nat.ble i 8709121 then (if Nat.ble i 8709120 then 4354560 else -4354560) else (if Nat.ble i 8750593 then -4354560 else -4385664)) else (if Nat.ble i 8833537 then (if Nat.ble i 8812800 then 4354560 else -4416768) else (if Nat.ble i 8999424 then 4447872 else 4510080))) else (if Nat.ble i 9289728 then (if Nat.ble i 9123841 then (if Nat.ble i 9082368 then 4541184 else -4510080) else (if Nat.ble i 9248256 then 4572288 else 4603392)) else (if Nat.ble i 9331201 then (if Nat.ble i 9331200 then 4665600 else -4665600) else (if Nat.ble i 9393409 then -4696704 else 4665600))))

def piece240 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 9704448 then (if Nat.ble i 9538560 then (if Nat.ble i 9517824 then (if Nat.ble i 9455617 then -4727808 else 4758912) else (if Nat.ble i 9517825 then -4758912 else 4727808)) else (if Nat.ble i 9621504 then (if Nat.ble i 9580033 then -4790016 else 4758912) else (if Nat.ble i 9683712 then 4790016 else 4852224))) else (if Nat.ble i 9994753 then (if Nat.ble i 9953280 then (if Nat.ble i 9745921 then (at9745921 (address e)) else 4976640) else -4976640) else (if Nat.ble i 10077696 then (if Nat.ble i 10036225 then -4976640 else 5038848) else (if Nat.ble i 10077697 then -5038848 else -5069952))))

def piece256 (i : ℕ) : ℤ :=
  (if Nat.ble i 10450945 then (if Nat.ble i 10264321 then (if Nat.ble i 10202113 then (if Nat.ble i 10160640 then 4976640 else -5101056) else (if Nat.ble i 10243584 then 5069952 else -5132160)) else (if Nat.ble i 10388737 then (if Nat.ble i 10368001 then -5132160 else -5194368) else (if Nat.ble i 10409472 then 5163264 else -5225472))) else (if Nat.ble i 10699777 then (if Nat.ble i 10658305 then -5287680 else (if Nat.ble i 10699776 then 5349888 else -5349888)) else (if Nat.ble i 10990080 then (if Nat.ble i 10741249 then -5349888 else 5443200) else (if Nat.ble i 10990081 then -5474304 else -5505408))))

def piece272 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 11238912 then (if Nat.ble i 11135233 then (if Nat.ble i 11052288 then (if Nat.ble i 11031553 then -5474304 else 5474304) else (if Nat.ble i 11073025 then -5536512 else -5567616)) else (if Nat.ble i 11176704 then (if Nat.ble i 11155969 then -5536512 else 5536512) else (if Nat.ble i 11197441 then -5598720 else 5567616))) else (if Nat.ble i 11446273 then (if Nat.ble i 11384064 then (if Nat.ble i 11238913 then -5598720 else 5692032) else (if Nat.ble i 11384065 then -5692032 else -5723136)) else (if Nat.ble i 11529217 then (if Nat.ble i 11529216 then (at11529216 (address e)) else -5723136) else (if Nat.ble i 11570688 then 5785344 else -5785344))))

def piece288 (i : ℕ) : ℤ :=
  (if Nat.ble i 12026881 then (if Nat.ble i 11778049 then (if Nat.ble i 11736577 then (if Nat.ble i 11653633 then -5785344 else -5816448) else (if Nat.ble i 11757313 then -5878656 else -5847552)) else (if Nat.ble i 11943937 then (if Nat.ble i 11798784 then 5847552 else -5971968) else -5971968)) else (if Nat.ble i 12358657 then (if Nat.ble i 12275713 then (if Nat.ble i 12068353 then -6034176 else -6096384) else (if Nat.ble i 12317185 then -6158592 else -6127488)) else (if Nat.ble i 12379393 then (if Nat.ble i 12379392 then 6189696 else -6189696) else (if Nat.ble i 12503809 then -6251904 else -6220800))))

def piece304 (i : ℕ) : ℤ :=
  (if Nat.ble i 13042944 then (if Nat.ble i 12752641 then (if Nat.ble i 12669696 then (if Nat.ble i 12607488 then 6251904 else 6283008) else (if Nat.ble i 12690433 then -6345216 else -6376320)) else (if Nat.ble i 12980736 then (if Nat.ble i 12897793 then -6407424 else 6438528) else (if Nat.ble i 13001473 then -6500736 else 6469632))) else (if Nat.ble i 13436929 then (if Nat.ble i 13188096 then (if Nat.ble i 13167360 then 6531840 else 6594048) else (if Nat.ble i 13229569 then -6594048 else -6718464)) else (if Nat.ble i 13602816 then (if Nat.ble i 13519873 then -6718464 else 6749568) else (if Nat.ble i 13623553 then -6811776 else -6780672))))

def piece320 (i : ℕ) : ℤ :=
  (if Nat.ble i 14432257 then (if Nat.ble i 14141953 then (if Nat.ble i 14017537 then -6967296 else -7029504) else (if Nat.ble i 14266369 then (if Nat.ble i 14224896 then 7060608 else -7091712) else (if Nat.ble i 14307841 then -7122816 else -7216128))) else (if Nat.ble i 15137281 then (if Nat.ble i 14764033 then (if Nat.ble i 14515201 then -7216128 else -7340544) else (if Nat.ble i 14929920 then 7464960 else -7527168)) else (if Nat.ble i 15178753 then (if Nat.ble i 15178752 then 7527168 else -7589376) else (if Nat.ble i 15261696 then 7589376 else -7589376))))

def piece336 (i : ℕ) : ℤ :=
  (if Nat.ble i 15987457 then (if Nat.ble i 15552000 then (if Nat.ble i 15489792 then (if Nat.ble i 15427585 then -7713792 else 7682688) else (if Nat.ble i 15510528 then 7651584 else 7776000)) else (if Nat.ble i 15759361 then (if Nat.ble i 15697152 then 7744896 else -7838208) else (if Nat.ble i 15842304 then 7869312 else -7993728))) else (if Nat.ble i 16215552 then (if Nat.ble i 16111873 then (if Nat.ble i 16028928 then 7962624 else -8024832) else (if Nat.ble i 16174081 then -8087040 else 8055936)) else (if Nat.ble i 16402177 then -8180352 else (if Nat.ble i 16422912 then 8211456 else -8273664))))

def piece352 (i : ℕ) : ℤ :=
  (if Nat.ble i 17791488 then (if Nat.ble i 17438977 then (if Nat.ble i 17107200 then (if Nat.ble i 17003521 then -8398080 else 8491392) else (if Nat.ble i 17190145 then -8491392 else -8615808)) else (if Nat.ble i 17604864 then (if Nat.ble i 17542656 then 8771328 else 8740224) else (if Nat.ble i 17625601 then -8709120 else 8895744))) else (if Nat.ble i 18206209 then (if Nat.ble i 17998849 then (if Nat.ble i 17998848 then 8895744 else -8957952) else (if Nat.ble i 18019584 then 8957952 else -9051264)) else (if Nat.ble i 18351360 then (if Nat.ble i 18247681 then -9020160 else 9144576) else (if Nat.ble i 18434304 then 9175680 else -9113472))))

def piece368 (i : ℕ) : ℤ :=
  (if Nat.ble i 19491841 then (if Nat.ble i 18849025 then (if Nat.ble i 18579456 then (if Nat.ble i 18475777 then -9144576 else 9206784) else (if Nat.ble i 18662400 then 9331200 else -9424512)) else (if Nat.ble i 19201537 then (if Nat.ble i 18973440 then 9393408 else -9580032) else (if Nat.ble i 19491840 then 9642240 else -9704448))) else (if Nat.ble i 19968768 then (if Nat.ble i 19678464 then (if Nat.ble i 19533312 then 9766656 else 9735552) else (if Nat.ble i 19823616 then 9859968 else 9891072)) else (if Nat.ble i 20238336 then (if Nat.ble i 20134656 then 9984384 else 10015488) else (if Nat.ble i 20259073 then -10046592 else 10108800))))

def piece384 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 21067777 then (if Nat.ble i 20901888 then (if Nat.ble i 20487168 then (if Nat.ble i 20445697 then -10171008 else 10139904) else (if Nat.ble i 20632321 then -10264320 else 10450944)) else (if Nat.ble i 20964096 then (if Nat.ble i 20901889 then -10450944 else 10388736) else (if Nat.ble i 20984833 then -10450944 else (at21067777 (address e))))) else (if Nat.ble i 21150720 then (if Nat.ble i 21109248 then 10450944 else (if Nat.ble i 21129984 then 10482048 else 10575360)) else (if Nat.ble i 21482496 then (if Nat.ble i 21337345 then -10606464 else 10637568) else (if Nat.ble i 21606913 then -10699776 else 10730880))))

def piece400 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 22726656 then (if Nat.ble i 22208257 then (if Nat.ble i 22063104 then (if Nat.ble i 21980161 then -10948608 else 10948608) else (if Nat.ble i 22125313 then -10979712 else -11010816)) else (if Nat.ble i 22394880 then (if Nat.ble i 22228993 then (at22228993 (address e)) else 11197440) else (if Nat.ble i 22436352 then 11166336 else 11259648))) else (if Nat.ble i 23058432 then (if Nat.ble i 22913280 then 11352960 else (if Nat.ble i 22934017 then -11415168 else 11446272)) else (if Nat.ble i 23182849 then (if Nat.ble i 23058433 then -11477376 else -11508480) else (if Nat.ble i 23203584 then 11539584 else -11570688))))

def piece416 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 23956992 then (if Nat.ble i 23473152 then (if Nat.ble i 23431680 then (if Nat.ble i 23307264 then 11570688 else 11664000) else (if Nat.ble i 23431681 then (at23431681 (address e)) else 11632896)) else (if Nat.ble i 23846400 then (if Nat.ble i 23680513 then -11788416 else 11819520) else (if Nat.ble i 23867137 then -11881728 else 11384064))) else (if Nat.ble i 24115969 then (if Nat.ble i 24053760 then (if Nat.ble i 23991553 then -11912832 else 11943936) else (if Nat.ble i 24074497 then -11943936 else -11975040)) else (if Nat.ble i 24302592 then (if Nat.ble i 24281856 then 12037248 else 12068352) else (if Nat.ble i 24344064 then 12068352 else -12161664))))

def piece432 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 24800257 then (if Nat.ble i 24613633 then (if Nat.ble i 24509952 then (if Nat.ble i 24489217 then -12161664 else 12254976) else (if Nat.ble i 24530688 then 12161664 else -12223872)) else (if Nat.ble i 24696577 then (if Nat.ble i 24675841 then -12286080 else -12254976) else (if Nat.ble i 24738049 then (at24738049 (address e)) else -12317184))) else (if Nat.ble i 25049089 then (if Nat.ble i 24924673 then (if Nat.ble i 24841728 then 12317184 else -12379392) else -12441600) else (if Nat.ble i 25297921 then (if Nat.ble i 25090560 then 12441600 else -12566016) else (if Nat.ble i 25318657 then -12566016 else -12690432))))

def piece448 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 26293249 then (if Nat.ble i 25961472 then (if Nat.ble i 25774848 then (if Nat.ble i 25691905 then -12752640 else 12783744) else (if Nat.ble i 25795585 then -12814848 else 12877056)) else (if Nat.ble i 26106625 then (if Nat.ble i 26044417 then (at26044417 (address e)) else -12970368) else (if Nat.ble i 26148096 then 12970368 else -13094784))) else (if Nat.ble i 26728705 then (if Nat.ble i 26542081 then (if Nat.ble i 26542080 then 13219200 else -13188096) else (if Nat.ble i 26707968 then 13250304 else -13281408)) else (if Nat.ble i 26790913 then (if Nat.ble i 26770176 then 13281408 else -13312512) else (if Nat.ble i 26915329 then -13374720 else -13405824))))

def piece464 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 27412993 then (if Nat.ble i 27164161 then (if Nat.ble i 27060481 then (if Nat.ble i 27039744 then 13468032 else -13436928) else (if Nat.ble i 27101953 then -13468032 else (at27164161 (address e)))) else (if Nat.ble i 27288577 then (if Nat.ble i 27226369 then -13530240 else -13561344) else (if Nat.ble i 27350785 then (at27350785 (address e)) else -13623552))) else (if Nat.ble i 27661825 then (if Nat.ble i 27537409 then (if Nat.ble i 27433729 then -13654656 else (at27537409 (address e))) else (if Nat.ble i 27599617 then -13716864 else -13747968)) else (if Nat.ble i 27786241 then (if Nat.ble i 27682561 then -13747968 else -13810176) else (if Nat.ble i 27869184 then 13934592 else -13872384))))

def piece480 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 28843777 then (if Nat.ble i 28512000 then (if Nat.ble i 28283905 then (if Nat.ble i 28097281 then -13996800 else (at28283905 (address e))) else (if Nat.ble i 28318465 then -14681088 else 14152320)) else (if Nat.ble i 28677889 then (if Nat.ble i 28532737 then -14183424 else -14245632) else (if Nat.ble i 28781569 then -14338944 else -14370048))) else (if Nat.ble i 29279233 then (if Nat.ble i 29154816 then (if Nat.ble i 28947456 then 14370048 else 14525568) else (if Nat.ble i 29196289 then -14525568 else -14587776)) else (if Nat.ble i 29403649 then (if Nat.ble i 29299969 then -14587776 else (at29403649 (address e))) else -14712192)))

def piece496 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 30212353 then (if Nat.ble i 29901313 then (if Nat.ble i 29776897 then (if Nat.ble i 29611009 then -14743296 else -14836608) else (if Nat.ble i 29859840 then 14929920 else -14867712)) else (if Nat.ble i 29963521 then (if Nat.ble i 29942784 then 14867712 else -14929920) else (if Nat.ble i 30150144 then 15023232 else -15023232))) else (if Nat.ble i 30647809 then (if Nat.ble i 30523393 then (if Nat.ble i 30398977 then -15147648 else (at30523393 (address e))) else (if Nat.ble i 30647808 then 15240960 else -15240960)) else (if Nat.ble i 30917377 then (if Nat.ble i 30834433 then -15334272 else -15365376) else (if Nat.ble i 30958849 then -15427584 else (at31021057 (address e))))))

def piece512 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 32203009 then (if Nat.ble i 31746817 then (if Nat.ble i 31456513 then (if Nat.ble i 31394305 then -15645312 else (at31456513 (address e))) else (if Nat.ble i 31726080 then 15863040 else -15800832)) else (if Nat.ble i 31954177 then -15831936 else (if Nat.ble i 31974912 then 15894144 else -16049664))) else (if Nat.ble i 33011713 then (if Nat.ble i 32742144 then (if Nat.ble i 32617728 then 16174080 else 16267392) else (if Nat.ble i 32762881 then -16298496 else -16454016)) else (if Nat.ble i 33136129 then (if Nat.ble i 33115393 then -16454016 else -16516224) else (if Nat.ble i 33384961 then -16609536 else -16671744))))

def piece528 (i : ℕ) : ℤ :=
  (if Nat.ble i 34815745 then (if Nat.ble i 33882625 then (if Nat.ble i 33716736 then (if Nat.ble i 33571585 then -16702848 else 16733952) else (if Nat.ble i 33737472 then 16765056 else -16858368)) else (if Nat.ble i 34428673 then (if Nat.ble i 34200576 then 16422912 else -16578432) else (if Nat.ble i 34629121 then -17262720 else -17356032))) else (if Nat.ble i 35914752 then (if Nat.ble i 35002369 then (if Nat.ble i 34981633 then -17387136 else -17418240) else (if Nat.ble i 35500033 then -17667072 else 17853696)) else (if Nat.ble i 36910080 then (if Nat.ble i 36288001 then -18040320 else 18351360) else (if Nat.ble i 36993025 then -18413568 else -18569088))))

def piece544 (i : ℕ) : ℤ :=
  (if Nat.ble i 38990592 then (if Nat.ble i 37594369 then (if Nat.ble i 37345537 then (if Nat.ble i 37304064 then 18537984 else -18569088) else (if Nat.ble i 37469953 then -18631296 else -18693504)) else (if Nat.ble i 38154241 then (if Nat.ble i 38092033 then -18942336 else -18973440) else (if Nat.ble i 38340865 then -19066752 else 18817920))) else (if Nat.ble i 40207105 then (if Nat.ble i 39564289 then (if Nat.ble i 39073537 then -18880128 else -19657728) else (if Nat.ble i 39979009 then -19906560 else -19999872)) else (if Nat.ble i 40766977 then (if Nat.ble i 40518145 then -20155392 else -20279808) else (if Nat.ble i 40856832 then 19751040 else -19875456))))

def piece560 (i : ℕ) : ℤ :=
  (if Nat.ble i 43068673 then (if Nat.ble i 42723072 then (if Nat.ble i 41513473 then (if Nat.ble i 41140225 then -20466432 else -20653056) else (if Nat.ble i 41803776 then 20901888 else 20684160)) else (if Nat.ble i 43006464 then (if Nat.ble i 42964993 then -21399552 else 21399552) else -21430656)) else (if Nat.ble i 44250625 then (if Nat.ble i 43504128 then (if Nat.ble i 43379713 then -21586176 else 21648384) else (if Nat.ble i 43690752 then 21679488 else -22021632)) else (if Nat.ble i 44810497 then (if Nat.ble i 44623873 then -22208256 else -22301568) else (if Nat.ble i 45059329 then -22425984 else -22457088))))

def piece576 (i : ℕ) : ℤ :=
  (if Nat.ble i 46759680 then (if Nat.ble i 45868033 then (if Nat.ble i 45515521 then (if Nat.ble i 45370369 then -22519296 else -22612608) else (if Nat.ble i 45639936 then 22643712 else -22830336)) else (if Nat.ble i 46676737 then (if Nat.ble i 45992449 then -22892544 else -23234688) else (if Nat.ble i 46738945 then -23265792 else 23203584))) else (if Nat.ble i 48107520 then (if Nat.ble i 47236609 then (if Nat.ble i 47112192 then 23390208 else -23514624) else (if Nat.ble i 47485441 then -23639040 else 23887872)) else (if Nat.ble i 48736512 then (if Nat.ble i 48231936 then 24012288 else 23639040) else (if Nat.ble i 48874753 then -24261120 else -24385536))))

def piece592 (i : ℕ) : ℤ :=
  (if Nat.ble i 50969089 then (if Nat.ble i 50098177 then (if Nat.ble i 49289473 then (if Nat.ble i 49227264 then 24509952 else -24541056) else (if Nat.ble i 49476097 then -24634368 else -24883200)) else (if Nat.ble i 50720257 then (if Nat.ble i 50471425 then -25132032 else -25256448) else (if Nat.ble i 50761728 then 25194240 else -25380864))) else (if Nat.ble i 51404545 then (if Nat.ble i 51342336 then (if Nat.ble i 51093505 then -25443072 else 25505280) else (if Nat.ble i 51342337 then -25505280 else -25536384)) else (if Nat.ble i 51715585 then (if Nat.ble i 51466753 then -25567488 else -25754112) else (if Nat.ble i 51757056 then 25691904 else -25816320))))

def piece608 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 53726977 then (if Nat.ble i 52835329 then (if Nat.ble i 52337665 then (if Nat.ble i 52088833 then -25878528 else -26002944) else -26251776) else (if Nat.ble i 53084161 then (if Nat.ble i 53021953 then -26345088 else -26376192) else -26687232)) else (if Nat.ble i 54328321 then (if Nat.ble i 54017281 then (if Nat.ble i 53830657 then -26749440 else -26842752) else (if Nat.ble i 54203905 then -26936064 else -26998272)) else (if Nat.ble i 54514945 then (if Nat.ble i 54452737 then (at54452737 (address e)) else -27153792) else (if Nat.ble i 54577152 then 27122688 else -27122688))))

def piece624 (i : ℕ) : ℤ :=
  (if Nat.ble i 56443393 then (if Nat.ble i 55572481 then (if Nat.ble i 55074817 then (if Nat.ble i 54825985 then -27247104 else -27402624) else (if Nat.ble i 55247616 then 26904960 else -27620352)) else (if Nat.ble i 55945729 then (if Nat.ble i 55634689 then -27651456 else -27869184) else (if Nat.ble i 56318977 then -27993600 else -28055808))) else (if Nat.ble i 56941057 then (if Nat.ble i 56692225 then (if Nat.ble i 56567809 then -28118016 else -28180224) else (if Nat.ble i 56927232 then 27744768 else -28366848)) else (if Nat.ble i 57314305 then (if Nat.ble i 56961793 then -28304640 else -28491264) else (if Nat.ble i 57583873 then -28615680 else -28646784))))

def piece640 (i : ℕ) : ℤ :=
  (if Nat.ble i 63915264 then (if Nat.ble i 61053696 then (if Nat.ble i 58288896 then (if Nat.ble i 57874177 then -28771200 else 28926720) else (if Nat.ble i 60486913 then -30077568 else 29766528)) else (if Nat.ble i 62125056 then (if Nat.ble i 61627392 then 30606336 else 30855168) else (if Nat.ble i 62214912 then 30326400 else 31197312))) else (if Nat.ble i 64758529 then (if Nat.ble i 64143361 then (if Nat.ble i 64115712 then 31850496 else -31352832) else (if Nat.ble i 64613376 then 32099328 else -32223744)) else (if Nat.ble i 65318401 then (if Nat.ble i 64986624 then 32285952 else -32503680) else (if Nat.ble i 65608705 then -32596992 else 32379264))))

def piece656 (i : ℕ) : ℤ :=
  (if Nat.ble i 70170624 then (if Nat.ble i 68705280 then (if Nat.ble i 67640833 then (if Nat.ble i 66604033 then -33094656 else -33654528) else (if Nat.ble i 67792897 then -33156864 else 33592320)) else (if Nat.ble i 69175296 then (if Nat.ble i 68788225 then -33654528 else 34432128) else (if Nat.ble i 69783553 then -34152192 else 34929792))) else (if Nat.ble i 71829505 then (if Nat.ble i 71041537 then (if Nat.ble i 70571520 then 34525440 else -35365248) else (if Nat.ble i 71456257 then -35520768 else -35707392)) else (if Nat.ble i 74483712 then (if Nat.ble i 72437760 then 35458560 else 37013760) else (if Nat.ble i 74732545 then -37138176 else -37262592))))

def piece672 (i : ℕ) : ℤ :=
  (if Nat.ble i 77884417 then (if Nat.ble i 76267009 then (if Nat.ble i 76142593 then (if Nat.ble i 75313153 then -37449216 else -37822464) else (if Nat.ble i 76204801 then -37853568 else -37977984)) else (if Nat.ble i 77137921 then (if Nat.ble i 76681729 then -38133504 else -38320128) else (if Nat.ble i 77386753 then -38537856 else -38786688))) else (if Nat.ble i 80372737 then (if Nat.ble i 78506497 then (if Nat.ble i 77988097 then -38786688 else -39097728) else (if Nat.ble i 80144641 then -39813120 else -40030848)) else (if Nat.ble i 80642305 then (if Nat.ble i 80441856 then 39408768 else -40061952) else (if Nat.ble i 83427840 then 40901760 else 41803776))))

def piece688 (i : ℕ) : ℤ :=
  (if Nat.ble i 97175808 then (if Nat.ble i 95268097 then (if Nat.ble i 92116224 then (if Nat.ble i 91929600 then 45100800 else 45194112) else (if Nat.ble i 94749696 then 46531584 else -46811520)) else (if Nat.ble i 96215040 then (if Nat.ble i 95910912 then 47091456 else 47775744) else (if Nat.ble i 96263425 then -47309184 else 47744640))) else (if Nat.ble i 100942848 then (if Nat.ble i 99042048 then (if Nat.ble i 98578945 then -49019904 else 48677760) else (if Nat.ble i 100908288 then 49610880 else 50015232)) else (if Nat.ble i 103182337 then (if Nat.ble i 102684672 then 51010560 else -51259392) else (if Nat.ble i 104509440 then 52254720 else -52254720))))

def piece704 (i : ℕ) : ℤ :=
  (if Nat.ble i 163897344 then (if Nat.ble i 124381440 then (if Nat.ble i 113889024 then (if Nat.ble i 106334208 then 52814592 else 56049408) else (if Nat.ble i 114296832 then 56733696 else 61243776)) else (if Nat.ble i 154441728 then (if Nat.ble i 125411328 then 62705664 else 76702464) else (if Nat.ble i 156930049 then -77884416 else 81368064))) else (if Nat.ble i 177320449 then (if Nat.ble i 170436096 then (if Nat.ble i 169440768 then 83638656 else 84136320) else (if Nat.ble i 175454209 then -86624640 else -87557760)) else (if Nat.ble i 181910016 then (if Nat.ble i 179186689 then -88490880 else 89330688) else (if Nat.ble i 184882176 then 91819008 else -91570176))))

def piece720 (i : ℕ) : ℤ :=
  (if Nat.ble i 195803137 then (if Nat.ble i 194213376 then (if Nat.ble i 192430080 then (if Nat.ble i 191649025 then -94711680 else 95551488) else (if Nat.ble i 192748033 then -95271552 else 96484608)) else (if Nat.ble i 194807809 then (if Nat.ble i 194586624 then 96671232 else -95738112) else (if Nat.ble i 194959872 then 96857856 else -96235776))) else (if Nat.ble i 201484800 then (if Nat.ble i 200441088 then (if Nat.ble i 199632385 then -98661888 else 99035136) else (if Nat.ble i 201436416 then 99532800 else 99035136)) else (if Nat.ble i 203351040 then (if Nat.ble i 202431744 then 100030464 else 99968256) else (if Nat.ble i 205369344 then 102021120 else -102207744))))

def piece736 (i : ℕ) : ℤ :=
  (if Nat.ble i 220948993 then (if Nat.ble i 210560257 then (if Nat.ble i 209018880 then (if Nat.ble i 208694017 then -103140864 else 104509440) else (if Nat.ble i 209018881 then -104509440 else -104073984)) else (if Nat.ble i 212426497 then (if Nat.ble i 210795264 then 103638528 else -105007104) else (if Nat.ble i 218585089 then -108086400 else -109268352))) else (if Nat.ble i 224895744 then (if Nat.ble i 223810561 then (if Nat.ble i 223437313 then -110512512 else -110699136) else (if Nat.ble i 224211457 then -109983744 else 110636928)) else (if Nat.ble i 226423297 then (if Nat.ble i 226029313 then -111818880 else -111943296) else (if Nat.ble i 226444033 then -111974400 else 111943296))))

def piece752 (i : ℕ) : ℤ :=
  (if Nat.ble i 239590657 then (if Nat.ble i 235484929 then (if Nat.ble i 234116353 then (if Nat.ble i 228455424 then 112938624 else -115800192) else (if Nat.ble i 234351361 then -115364736 else -116484480)) else (if Nat.ble i 237047040 then (if Nat.ble i 235961857 then -116671104 else 116733312) else (if Nat.ble i 237828097 then -117604224 else -118537344))) else (if Nat.ble i 248216833 then (if Nat.ble i 241712640 then (if Nat.ble i 239694337 then -118537344 else 119066112) else (if Nat.ble i 246730753 then -121554432 else -122798592)) else (if Nat.ble i 251188992 then (if Nat.ble i 250566912 then 123451776 else 123762816) else (if Nat.ble i 252094465 then -124695936 else 124447104))))

def piece768 (i : ℕ) : ℤ :=
  (if Nat.ble i 260354305 then (if Nat.ble i 256476672 then (if Nat.ble i 255232512 then (if Nat.ble i 252737281 then -125038080 else 125784576) else (if Nat.ble i 256227840 then 126282240 else 126406656)) else (if Nat.ble i 256677121 then (if Nat.ble i 256621825 then -126437760 else -127028736) else (if Nat.ble i 258114817 then -127184256 else -128304000))) else (if Nat.ble i 262220545 then (if Nat.ble i 261100801 then (if Nat.ble i 260478721 then -128366208 else -128677248) else (if Nat.ble i 261902593 then -129641472 else -129237120)) else (if Nat.ble i 263091457 then (if Nat.ble i 262780417 then -129517056 else -129672576) else (if Nat.ble i 264522241 then -130387968 else -130636800))))

def piece784 (i : ℕ) : ℤ :=
  (if Nat.ble i 278166529 then (if Nat.ble i 269104897 then (if Nat.ble i 268406784 then (if Nat.ble i 265766401 then -131010048 else 133622784) else (if Nat.ble i 268752385 then -132503040 else -132658560)) else (if Nat.ble i 276175873 then (if Nat.ble i 269471233 then -133373952 else -136173312) else (if Nat.ble i 277171201 then -136670976 else -137168640))) else (if Nat.ble i 285486337 then (if Nat.ble i 284159233 then (if Nat.ble i 283468033 then -140372352 else -140123520) else (if Nat.ble i 285403393 then -140745600 else -140807808)) else (if Nat.ble i 286191361 then (if Nat.ble i 286025473 then -141056640 else -141149952) else (if Nat.ble i 286212097 then -141149952 else -141181056))))

def piece800 (i : ℕ) : ℤ :=
  (if Nat.ble i 293801473 then (if Nat.ble i 289260289 then (if Nat.ble i 289135873 then (if Nat.ble i 287165953 then -141647616 else -142611840) else (if Nat.ble i 289170433 then -143171712 else -142674048)) else (if Nat.ble i 290877697 then (if Nat.ble i 289384705 then -142736256 else -143482752) else (if Nat.ble i 291250945 then -143669376 else -144944640))) else (if Nat.ble i 313189633 then (if Nat.ble i 306906625 then (if Nat.ble i 299068417 then -147557376 else -151476480) else (if Nat.ble i 312961537 then -154431360 else -154555776)) else (if Nat.ble i 330690817 then (if Nat.ble i 317855233 then -156888576 else -163264896) else (if Nat.ble i 364843009 then -180247680 else -181118592))))

def piece816 (i : ℕ) : ℤ :=
  (if Nat.ble i 530952192 then (if Nat.ble i 503781121 then (if Nat.ble i 470707200 then (if Nat.ble i 428737536 then 212751360 else 233653248) else (if Nat.ble i 481178881 then -237510144 else -248707584)) else (if Nat.ble i 520915968 then (if Nat.ble i 516146688 then 254306304 else 256794624) else (if Nat.ble i 527219712 then 259842816 else 261709056))) else (if Nat.ble i 627720193 then (if Nat.ble i 537670656 then (if Nat.ble i 534781440 then 262766592 else 265068288) else (if Nat.ble i 543891456 then 268178688 else -311537664)) else (if Nat.ble i 655589376 then (if Nat.ble i 637756416 then 313590528 else 325472256) else (if Nat.ble i 666067968 then 328707072 else -344321280))))

def piece832 (i : ℕ) : ℤ :=
  (if Nat.ble i 1009525248 then (if Nat.ble i 904255489 then (if Nat.ble i 774102529 then (if Nat.ble i 760098816 then 377726976 else -382485888) else (if Nat.ble i 864608256 then 429981696 else -449390592)) else (if Nat.ble i 983384064 then (if Nat.ble i 941580289 then -467306496 else 488208384) else (if Nat.ble i 986093568 then 485720064 else 497228544))) else (if Nat.ble i 1254928896 then (if Nat.ble i 1023708672 then (if Nat.ble i 1016243712 then 500587776 else 504320256) else (if Nat.ble i 1192402944 then 592717824 else 618596352)) else (if Nat.ble i 1317634560 then (if Nat.ble i 1276909057 then -629793792 else 649949184) else (if Nat.ble i 1502433792 then 741768192 else 949542912))))

def piece848 (i : ℕ) : ℤ :=
  (if Nat.ble i 5019828480 then (if Nat.ble i 3367650816 then (if Nat.ble i 2707902720 then (if Nat.ble i 1994125824 then 985872384 else 1312339968) else (if Nat.ble i 3308179969 then -1628107776 else 1657221120)) else (if Nat.ble i 4148651520 then (if Nat.ble i 3409454592 then 1678123008 else 2045399040) else (if Nat.ble i 4476446208 then 2208135168 else 2452488192))) else (if Nat.ble i 5330066688 then (if Nat.ble i 5098722048 then (if Nat.ble i 5051858688 then 2467293696 else 2490621696) else (if Nat.ble i 5191204608 then 2536593408 else 2604524544)) else (if Nat.ble i 8982148608 then (if Nat.ble i 5522690305 then -2698334208 else 4383673344) else (if Nat.ble i 9015879169 then -4402335744 else 4567311360))))

def piece864 (i : ℕ) : ℤ :=
  (if Nat.ble i 21260450304 then (if Nat.ble i 13029857280 then (if Nat.ble i 10875331584 then 5319530496 else 6379057152) else (if Nat.ble i 16781294593 then -8184084480 else (if Nat.ble i 17212741632 then 8394347520 else 10389731328))) else (if Nat.ble i 88229450112 then (if Nat.ble i 86167902337 then -41689810944 else 42685138944) else (if Nat.ble i 89624982912 then 43371915264 else (if Nat.ble i 100724525952 then 48801429504 else 52812103680))))

def convert (e : Row) : ℤ :=
  let i := 2 * e.1.natAbs + (if e.1 < 0 then 1 else 0)
  (if Nat.ble i 24447745 then (if Nat.ble i 7962625 then (if Nat.ble i 3483648 then (if Nat.ble i 1804032 then (if Nat.ble i 559872 then (piece0 i) else (if Nat.ble i 1244160 then (piece16 i) else (piece32 i))) else (if Nat.ble i 2363905 then (piece48 i) else (if Nat.ble i 2840832 then (piece64 i) else (piece80 i)))) else (if Nat.ble i 5391361 then (if Nat.ble i 3981313 then (piece96 i) else (if Nat.ble i 4852224 then (piece112 i e) else (piece128 i))) else (if Nat.ble i 6511104 then (if Nat.ble i 5909761 then (piece144 i e) else (piece160 i)) else (if Nat.ble i 7050241 then (piece176 i) else (piece192 i))))) else (if Nat.ble i 13644289 then (if Nat.ble i 10139905 then (if Nat.ble i 8667649 then (piece208 i) else (if Nat.ble i 9414144 then (piece224 i) else (piece240 i e))) else (if Nat.ble i 11570689 then (if Nat.ble i 11010817 then (piece256 i) else (piece272 i e)) else (if Nat.ble i 12524545 then (piece288 i) else (piece304 i)))) else (if Nat.ble i 18434305 then (if Nat.ble i 15261697 then (piece320 i) else (if Nat.ble i 16630273 then (piece336 i) else (piece352 i))) else (if Nat.ble i 21669120 then (if Nat.ble i 20321280 then (piece368 i) else (piece384 i e)) else (if Nat.ble i 23245057 then (piece400 i e) else (piece416 i e)))))) else (if Nat.ble i 66279168 then (if Nat.ble i 37241857 then (if Nat.ble i 27910657 then (if Nat.ble i 25484545 then (piece432 i e) else (if Nat.ble i 26977537 then (piece448 i e) else (piece464 i e))) else (if Nat.ble i 31021057 then (if Nat.ble i 29590273 then (piece480 i e) else (piece496 i e)) else (if Nat.ble i 33509377 then (piece512 i e) else (piece528 i)))) else (if Nat.ble i 49102849 then (if Nat.ble i 41064193 then (piece544 i) else (if Nat.ble i 45183745 then (piece560 i) else (piece576 i))) else (if Nat.ble i 54577153 then (if Nat.ble i 51964417 then (piece592 i) else (piece608 i e)) else (if Nat.ble i 57625345 then (piece624 i) else (piece640 i))))) else (if Nat.ble i 252557568 then (if Nat.ble i 104509441 then (if Nat.ble i 74836225 then (piece656 i) else (if Nat.ble i 83607552 then (piece672 i) else (piece688 i))) else (if Nat.ble i 206827777 then (if Nat.ble i 185345281 then (piece704 i) else (piece720 i)) else (if Nat.ble i 226464768 then (piece736 i) else (piece752 i)))) else (if Nat.ble i 366584833 then (if Nat.ble i 265019905 then (piece768 i) else (if Nat.ble i 286295041 then (piece784 i) else (piece800 i))) else (if Nat.ble i 1930314240 then (if Nat.ble i 697462273 then (piece816 i) else (piece832 i)) else (if Nat.ble i 9351912960 then (piece848 i) else (piece864 i)))))))

end Bilayer.Triplet.Cluster.Stamp.LevelFive.Forward.Proofs
