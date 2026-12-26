module

public import Bilayer.Contour.Column.Retag
public import Bilayer.Contour.Forward.Rows
public import Bilayer.Below.Forward.Rows

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Below.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def address (e : Row) : ℕ :=
  e.2.foldl (fun k p => 16777216 * k + p.1 * 4096 + p.2) 0

def at4644864 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625321501436064 then 2291328 else (if Nat.ble k 621912466539554849 then (if Nat.ble k 604183942127827105 then (if Nat.ble k 603906797585176672 then (if Nat.ble k 603629790381607073 then 2291328 else (if Nat.ble k 603629791505426594 then 2291328 else (if Nat.ble k 603906728848922658 then (if Nat.ble k 603629791505684705 then 2291328 else 2244672) else 2244672))) else (if Nat.ble k 604179612800264226 then (if Nat.ble k 604179475361302560 then (if Nat.ble k 603906866287880287 then 2244672 else 2291328) else 2291328) else 2291328)) else 2291328) else 2291328))

def at5577984 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069714847779 then 2711232 else (if Nat.ble k 603898136750069794 then (if Nat.ble k 585896866882390241 then (if Nat.ble k 585888069714851874 then 2711232 else (if Nat.ble k 585888138434328611 then 2711232 else 2757888)) else (if Nat.ble k 585896866882398433 then 2757888 else 2711232)) else 2711232))

def at9745921 (k : ℕ) : ℤ :=
  (if Nat.ble k 604188341247813727 then (if Nat.ble k 603348245661751457 then -4841856 else -4795200) else -4841856)

def at11529216 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892537555093664 then (if Nat.ble k 585888069698848929 then (if Nat.ble k 585888001012402273 then (if Nat.ble k 585887998848141473 then 5702400 else (if Nat.ble k 585887999904847970 then 5702400 else (if Nat.ble k 585887999904848033 then 5702400 else 5609088))) else (if Nat.ble k 585888067584403552 then (if Nat.ble k 585888001012410465 then 5609088 else 5702400) else 5702400)) else (if Nat.ble k 585888138417801313 then (if Nat.ble k 585888070788589602 then 5702400 else (if Nat.ble k 585888070789105824 then 5702400 else (if Nat.ble k 585888070789114018 then 5702400 else 5609088))) else (if Nat.ble k 585892399059441826 then (if Nat.ble k 585888138417809505 then 5609088 else 5702400) else 5702400))) else 5702400)

def at21067777 (k : ℕ) : ℤ :=
  (if Nat.ble k 585896797105690785 then -10409472 else -10456128)

def at22228993 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625391294642338 then (if Nat.ble k 585888068624578656 then (if Nat.ble k 550140815335364705 then -10958976 else (if Nat.ble k 585047904302012513 then -10958976 else (if Nat.ble k 585048042831738976 then -10958976 else -11052288))) else (if Nat.ble k 585892536514914465 then -11052288 else -10958976)) else -10958976)

def at23431681 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892331363104865 then (if Nat.ble k 585892261586405473 then -11591424 else -11638080) else (if Nat.ble k 585892536481106018 then -11591424 else -11638080))

def at24738049 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902397390919713 then (if Nat.ble k 603898067996776481 then (if Nat.ble k 603893600190076961 then -12291264 else (if Nat.ble k 603893671057041313 then -12291264 else -12244608)) else -12244608) else (if Nat.ble k 603906867345361059 then -12244608 else (if Nat.ble k 603906867345373409 then -12244608 else -12291264)))

def at26044417 (k : ℕ) : ℤ :=
  (if Nat.ble k 604183942127818977 then (if Nat.ble k 603616594127886434 then (if Nat.ble k 585896865825175714 then (if Nat.ble k 567878068195432609 then -12897792 else (if Nat.ble k 585892605251164259 then -12944448 else -12897792)) else -12897792) else -12897792) else -12897792)

def at27164161 (k : ℕ) : ℤ :=
  (if Nat.ble k 585883740388067362 then (if Nat.ble k 585883602949113952 then (if Nat.ble k 585883533122074721 then -13504320 else (if Nat.ble k 585883533139114081 then -13504320 else (if Nat.ble k 585883602949113890 then -13504320 else -13457664))) else -13504320) else (if Nat.ble k 603898000384854050 then (if Nat.ble k 585883808067106913 then (if Nat.ble k 585883740388075618 then -13457664 else -13504320) else -13504320) else -13504320))

def at27350785 (k : ℕ) : ℤ :=
  (if Nat.ble k 603898137857366050 then (if Nat.ble k 603898069104072735 then (if Nat.ble k 603898000351299617 then -13550976 else -13597632) else (if Nat.ble k 603898069104072739 then -13597632 else (if Nat.ble k 603898069121112099 then -13597632 else -13550976))) else (if Nat.ble k 603906866288146658 then (if Nat.ble k 603906866237802721 then -13597632 else -13550976) else -13597632))

def at27537409 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069748922466 then -13644288 else -13690944)

def at28283905 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902469298329634 then (if Nat.ble k 603902400562071585 then (if Nat.ble k 603898069087557728 then -14064192 else (if Nat.ble k 603898069121112162 then -14064192 else -14017536)) else -14017536) else (if Nat.ble k 603902538034583586 then -14017536 else (if Nat.ble k 603902538034583650 then -14017536 else -14064192)))

def at29403649 (k : ℕ) : ℤ :=
  (if Nat.ble k 603906659038918750 then (if Nat.ble k 585892399075956834 then -14577408 else (if Nat.ble k 585892536447797345 then -14577408 else -14624064)) else -14624064)

def at30523393 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902398381033505 then (if Nat.ble k 585888000995367073 then -15183936 else (if Nat.ble k 585888070788589665 then -15183936 else -15137280)) else -15137280)

def at31021057 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892330339698785 then (if Nat.ble k 585883670578333793 then -15432768 else (if Nat.ble k 585883670611892322 then -15432768 else -15386112)) else -15386112)

def at31456513 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902467150850209 then (if Nat.ble k 603893737629296673 then -15650496 else -15603840) else (if Nat.ble k 603902468241365153 then -15603840 else -15650496))

def at54452737 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069698590882 then (if Nat.ble k 585887999938926690 then -27070848 else -26977536) else (if Nat.ble k 585888069732145312 then -26977536 else -27070848))

def piece0 (i : ℕ) : ℤ :=
  (if Nat.ble i 248833 then (if Nat.ble i 145152 then (if Nat.ble i 124416 then (if Nat.ble i 41472 then -57024 else 62208) else (if Nat.ble i 124417 then -62208 else 57024)) else (if Nat.ble i 186625 then (if Nat.ble i 186624 then 93312 else -93312) else (if Nat.ble i 248832 then 124416 else -124416))) else (if Nat.ble i 373248 then (if Nat.ble i 311040 then (if Nat.ble i 269569 then -119232 else 155520) else (if Nat.ble i 331777 then -243648 else 186624)) else (if Nat.ble i 497664 then (if Nat.ble i 373249 then -186624 else 248832) else (if Nat.ble i 497665 then -248832 else 279936))))

def piece16 (i : ℕ) : ℤ :=
  (if Nat.ble i 808705 then (if Nat.ble i 746496 then (if Nat.ble i 622080 then (if Nat.ble i 559873 then -279936 else 311040) else (if Nat.ble i 622081 then -311040 else 373248)) else (if Nat.ble i 767233 then (if Nat.ble i 746497 then -373248 else -368064) else (if Nat.ble i 808704 then 404352 else -404352))) else (if Nat.ble i 995328 then (if Nat.ble i 933120 then (if Nat.ble i 870913 then -435456 else 466560) else (if Nat.ble i 974593 then -502848 else 497664)) else (if Nat.ble i 1119744 then (if Nat.ble i 995329 then -497664 else 559872) else (if Nat.ble i 1119745 then -559872 else 622080))))

def piece32 (i : ℕ) : ℤ :=
  (if Nat.ble i 1492993 then (if Nat.ble i 1368576 then (if Nat.ble i 1306368 then (if Nat.ble i 1244161 then -622080 else 653184) else (if Nat.ble i 1306369 then -653184 else 684288)) else (if Nat.ble i 1396224 then (if Nat.ble i 1368577 then -684288 else -206496) else (if Nat.ble i 1492992 then 746496 else -746496))) else (if Nat.ble i 1679616 then (if Nat.ble i 1617409 then (if Nat.ble i 1617408 then 808704 else -808704) else (if Nat.ble i 1658880 then 798336 else 839808)) else (if Nat.ble i 1741824 then (if Nat.ble i 1679617 then -839808 else 870912) else (if Nat.ble i 1741825 then -870912 else 902016))))

def piece48 (i : ℕ) : ℤ :=
  (if Nat.ble i 2032128 then (if Nat.ble i 1928449 then (if Nat.ble i 1866240 then (if Nat.ble i 1804033 then -902016 else 933120) else (if Nat.ble i 1866241 then -933120 else -964224)) else (if Nat.ble i 1990656 then (if Nat.ble i 1949185 then -1052352 else 995328) else (if Nat.ble i 1990657 then -995328 else 938304))) else (if Nat.ble i 2239488 then (if Nat.ble i 2115073 then (if Nat.ble i 2115072 then 1057536 else -1057536) else (if Nat.ble i 2177281 then -1088640 else 1119744)) else (if Nat.ble i 2301697 then (if Nat.ble i 2239489 then -1119744 else -1150848) else (if Nat.ble i 2363904 then 1181952 else -1181952))))

def piece64 (i : ℕ) : ℤ :=
  (if Nat.ble i 2654208 then (if Nat.ble i 2488321 then (if Nat.ble i 2426113 then (if Nat.ble i 2405376 then 1171584 else -1213056) else (if Nat.ble i 2488320 then 1244160 else -1244160)) else (if Nat.ble i 2612736 then (if Nat.ble i 2550529 then -1275264 else 1306368) else (if Nat.ble i 2612737 then -1306368 else 1296000))) else (if Nat.ble i 2799360 then (if Nat.ble i 2737153 then (if Nat.ble i 2737152 then 1368576 else -1368576) else (if Nat.ble i 2757889 then -1363392 else 1399680)) else (if Nat.ble i 2820096 then (if Nat.ble i 2799361 then -1399680 else 1394496) else (if Nat.ble i 2820097 then -1441152 else 1342656))))

def piece80 (i : ℕ) : ℤ :=
  (if Nat.ble i 3110401 then (if Nat.ble i 2965249 then (if Nat.ble i 2861569 then (if Nat.ble i 2861568 then 1430784 else -1430784) else (if Nat.ble i 2944513 then -1456704 else -1404864)) else (if Nat.ble i 2985985 then (if Nat.ble i 2985984 then 1492992 else -1492992) else (if Nat.ble i 3110400 then 1555200 else -1555200))) else (if Nat.ble i 3234816 then (if Nat.ble i 3172608 then (if Nat.ble i 3151872 then 1544832 else 1586304) else (if Nat.ble i 3172609 then -1586304 else 1617408)) else (if Nat.ble i 3359232 then (if Nat.ble i 3234817 then -1617408 else 1679616) else (if Nat.ble i 3359233 then -1679616 else 1741824))))

def piece96 (i : ℕ) : ℤ :=
  (if Nat.ble i 3753217 then (if Nat.ble i 3608065 then (if Nat.ble i 3545857 then (if Nat.ble i 3483649 then -1741824 else -1772928) else (if Nat.ble i 3608064 then 1804032 else -1804032)) else (if Nat.ble i 3732480 then (if Nat.ble i 3649536 then 1793664 else 1866240) else (if Nat.ble i 3732481 then -1866240 else -1861056))) else (if Nat.ble i 3856897 then (if Nat.ble i 3794689 then (if Nat.ble i 3794688 then 1897344 else -1897344) else (if Nat.ble i 3815425 then -1938816 else -1928448)) else (if Nat.ble i 3939841 then (if Nat.ble i 3939840 then 1954368 else -1954368) else (if Nat.ble i 3981312 then 1990656 else -1990656))))

def piece112 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 4354561 then (if Nat.ble i 4147201 then (if Nat.ble i 4043521 then (if Nat.ble i 4022784 then 1933632 else -2021760) else (if Nat.ble i 4105728 then 2052864 else -1995840)) else (if Nat.ble i 4230145 then (if Nat.ble i 4167937 then -2083968 else -2115072) else (if Nat.ble i 4292353 then -2146176 else -2177280))) else (if Nat.ble i 4644864 then (if Nat.ble i 4541185 then (if Nat.ble i 4478977 then -2239488 else -2270592) else (if Nat.ble i 4603392 then 2301696 else (at4644864 (address e)))) else (if Nat.ble i 4665601 then (if Nat.ble i 4665600 then 2332800 else -2332800) else (if Nat.ble i 4769281 then -2306880 else 2426112))))

def piece128 (i : ℕ) : ℤ :=
  (if Nat.ble i 5038849 then (if Nat.ble i 4955905 then (if Nat.ble i 4914433 then (if Nat.ble i 4852225 then -2426112 else -2457216) else (if Nat.ble i 4935169 then -2452032 else -2400192)) else (if Nat.ble i 4976641 then (if Nat.ble i 4976640 then 2488320 else -2488320) else (if Nat.ble i 5038848 then 2519424 else -2519424))) else (if Nat.ble i 5225473 then (if Nat.ble i 5101057 then (if Nat.ble i 5101056 then 2550528 else -2550528) else (if Nat.ble i 5225472 then 2612736 else -2612736)) else (if Nat.ble i 5308416 then (if Nat.ble i 5287681 then -2643840 else 2592000) else (if Nat.ble i 5349889 then -2674944 else -2617920))))

def piece144 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 5640192 then (if Nat.ble i 5557248 then (if Nat.ble i 5474304 then (if Nat.ble i 5412097 then -2706048 else 2737152) else (if Nat.ble i 5474305 then -2737152 else 2716416)) else (if Nat.ble i 5598720 then (if Nat.ble i 5577984 then (at5577984 (address e)) else 2799360) else (if Nat.ble i 5598721 then -2799360 else 2788992))) else (if Nat.ble i 5757697 then (if Nat.ble i 5723137 then (if Nat.ble i 5723136 then 2861568 else -2861568) else (if Nat.ble i 5743872 then 2809728 else -3643488)) else (if Nat.ble i 5806080 then (if Nat.ble i 5785345 then -2892672 else 2887488) else (if Nat.ble i 5847553 then -2923776 else -2954880))))

def piece160 (i : ℕ) : ℤ :=
  (if Nat.ble i 6158593 then (if Nat.ble i 6013440 then (if Nat.ble i 5951232 then (if Nat.ble i 5930497 then -2949696 else 2897856) else (if Nat.ble i 5971969 then -2985984 else 2928960)) else (if Nat.ble i 6137857 then (if Nat.ble i 6137856 then 2991168 else -2991168) else (if Nat.ble i 6158592 then 3079296 else -3079296))) else (if Nat.ble i 6345216 then (if Nat.ble i 6220800 then (if Nat.ble i 6200064 then 3022272 else 3110400) else (if Nat.ble i 6220801 then -3110400 else 3172608)) else (if Nat.ble i 6469632 then (if Nat.ble i 6345217 then -3172608 else 3234816) else (if Nat.ble i 6469633 then -3234816 else 3177792))))

def piece176 (i : ℕ) : ℤ :=
  (if Nat.ble i 6842880 then (if Nat.ble i 6656257 then (if Nat.ble i 6552576 then (if Nat.ble i 6531841 then -3265920 else 3214080) else (if Nat.ble i 6656256 then 3328128 else -3328128)) else (if Nat.ble i 6718465 then (if Nat.ble i 6718464 then 3359232 else -3359232) else (if Nat.ble i 6759937 then -3302208 else 3421440))) else (if Nat.ble i 6946560 then (if Nat.ble i 6905089 then (if Nat.ble i 6842881 then -3421440 else -3452544) else (if Nat.ble i 6925824 then 3447360 else 3395520)) else (if Nat.ble i 6967297 then (if Nat.ble i 6967296 then 3483648 else -3483648) else (if Nat.ble i 7008768 then 3426624 else -3462912))))

def piece192 (i : ℕ) : ℤ :=
  (if Nat.ble i 7464961 then (if Nat.ble i 7278337 then (if Nat.ble i 7091713 then (if Nat.ble i 7070976 then 3457728 else -3545856) else (if Nat.ble i 7153920 then 3576960 else -3639168)) else (if Nat.ble i 7382017 then (if Nat.ble i 7299072 then 3587328 else -3613248) else (if Nat.ble i 7464960 then 3732480 else -3732480))) else (if Nat.ble i 7713792 then (if Nat.ble i 7630848 then (if Nat.ble i 7527169 then -3763584 else 3737664) else (if Nat.ble i 7693056 then 3768768 else 3856896)) else (if Nat.ble i 7776001 then (if Nat.ble i 7713793 then -3856896 else -3888000) else (if Nat.ble i 7900417 then -3950208 else -3981312))))

def piece208 (i : ℕ) : ℤ :=
  (if Nat.ble i 8315137 then (if Nat.ble i 8149249 then (if Nat.ble i 8087040 then (if Nat.ble i 8004096 then 3924288 else 4043520) else (if Nat.ble i 8087041 then -4043520 else -4074624)) else (if Nat.ble i 8211457 then (if Nat.ble i 8190720 then 4017600 else -4105728) else (if Nat.ble i 8294400 then 4084992 else -4079808))) else (if Nat.ble i 8522496 then (if Nat.ble i 8398080 then (if Nat.ble i 8335873 then -4167936 else 4199040) else (if Nat.ble i 8460289 then -4230144 else 4261248)) else (if Nat.ble i 8543232 then (if Nat.ble i 8522497 then -4261248 else 4209408) else (if Nat.ble i 8543233 then -4209408 else -4271616))))

def piece224 (i : ℕ) : ℤ :=
  (if Nat.ble i 9020160 then (if Nat.ble i 8771329 then (if Nat.ble i 8709121 then (if Nat.ble i 8709120 then 4354560 else -4354560) else (if Nat.ble i 8750593 then -4344192 else -4385664)) else (if Nat.ble i 8833537 then (if Nat.ble i 8812800 then 4328640 else -4416768) else (if Nat.ble i 8999424 then 4421952 else 4510080))) else (if Nat.ble i 9289728 then (if Nat.ble i 9123841 then (if Nat.ble i 9082368 then 4541184 else -4484160) else (if Nat.ble i 9248256 then 4546368 else 4582656)) else (if Nat.ble i 9331201 then (if Nat.ble i 9331200 then 4665600 else -4665600) else (if Nat.ble i 9393409 then -4696704 else 4644864))))

def piece240 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 9704448 then (if Nat.ble i 9538560 then (if Nat.ble i 9517824 then (if Nat.ble i 9455617 then -4727808 else 4758912) else (if Nat.ble i 9517825 then -4758912 else 4707072)) else (if Nat.ble i 9621504 then (if Nat.ble i 9580033 then -4790016 else 4732992) else (if Nat.ble i 9683712 then 4764096 else 4852224))) else (if Nat.ble i 9994753 then (if Nat.ble i 9953280 then (if Nat.ble i 9745921 then (at9745921 (address e)) else 4976640) else (if Nat.ble i 9953281 then -4976640 else -4966272)) else (if Nat.ble i 10077696 then (if Nat.ble i 10036225 then -4955904 else 5038848) else (if Nat.ble i 10077697 then -5038848 else -5069952))))

def piece256 (i : ℕ) : ℤ :=
  (if Nat.ble i 10450945 then (if Nat.ble i 10264321 then (if Nat.ble i 10202113 then (if Nat.ble i 10160640 then 4924800 else -5101056) else (if Nat.ble i 10243584 then 5044032 else -5132160)) else (if Nat.ble i 10388737 then (if Nat.ble i 10368001 then -5106240 else -5194368) else (if Nat.ble i 10409472 then 5142528 else -5225472))) else (if Nat.ble i 10699777 then (if Nat.ble i 10658305 then (if Nat.ble i 10575361 then -5287680 else -5266944) else (if Nat.ble i 10699776 then 5349888 else -5349888)) else (if Nat.ble i 10990080 then (if Nat.ble i 10741249 then -5339520 else 5417280) else (if Nat.ble i 10990081 then -5463936 else -5505408))))

def piece272 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 11238912 then (if Nat.ble i 11135233 then (if Nat.ble i 11052288 then (if Nat.ble i 11031553 then -5453568 else 5448384) else (if Nat.ble i 11073025 then -5536512 else -5567616)) else (if Nat.ble i 11176704 then (if Nat.ble i 11155969 then -5515776 else 5510592) else (if Nat.ble i 11197441 then -5598720 else 5541696))) else (if Nat.ble i 11446273 then (if Nat.ble i 11384064 then (if Nat.ble i 11238913 then -5588352 else 5692032) else (if Nat.ble i 11384065 then -5692032 else -5723136)) else (if Nat.ble i 11529217 then (if Nat.ble i 11529216 then (at11529216 (address e)) else -5702400) else (if Nat.ble i 11570688 then 5785344 else -5785344))))

def piece288 (i : ℕ) : ℤ :=
  (if Nat.ble i 12026881 then (if Nat.ble i 11778049 then (if Nat.ble i 11736577 then (if Nat.ble i 11653633 then -5764608 else -5790528) else (if Nat.ble i 11757313 then -5878656 else -5826816)) else (if Nat.ble i 11943937 then (if Nat.ble i 11798784 then 5821632 else -5971968) else (if Nat.ble i 11985409 then -5961600 else -5951232))) else (if Nat.ble i 12358657 then (if Nat.ble i 12275713 then (if Nat.ble i 12068353 then -6034176 else -6075648) else (if Nat.ble i 12317185 then -6158592 else -6101568)) else (if Nat.ble i 12379393 then (if Nat.ble i 12379392 then 6189696 else -6189696) else (if Nat.ble i 12503809 then -6251904 else -6200064))))

def piece304 (i : ℕ) : ℤ :=
  (if Nat.ble i 13042944 then (if Nat.ble i 12752641 then (if Nat.ble i 12669696 then (if Nat.ble i 12607488 then 6225984 else 6257088) else (if Nat.ble i 12690433 then -6345216 else -6376320)) else (if Nat.ble i 12980736 then (if Nat.ble i 12897793 then -6386688 else 6412608) else (if Nat.ble i 13001473 then -6500736 else 6443712))) else (if Nat.ble i 13436929 then (if Nat.ble i 13188096 then (if Nat.ble i 13167360 then 6505920 else 6594048) else (if Nat.ble i 13229569 then -6583680 else -6718464)) else (if Nat.ble i 13602816 then (if Nat.ble i 13519873 then -6697728 else 6723648) else (if Nat.ble i 13623553 then -6811776 else -6759936))))

def piece320 (i : ℕ) : ℤ :=
  (if Nat.ble i 14432257 then (if Nat.ble i 14141953 then (if Nat.ble i 14017537 then (if Nat.ble i 13976065 then -6956928 else -6946560) else (if Nat.ble i 14121217 then -7013952 else -7008768)) else (if Nat.ble i 14266369 then (if Nat.ble i 14224896 then 7034688 else -7070976) else (if Nat.ble i 14307841 then -7107264 else -7216128))) else (if Nat.ble i 15137281 then (if Nat.ble i 14764033 then (if Nat.ble i 14515201 then -7195392 else -7319808) else (if Nat.ble i 14929920 then 7464960 else -7506432)) else (if Nat.ble i 15178753 then (if Nat.ble i 15178752 then 7496064 else -7589376) else (if Nat.ble i 15261696 then 7568640 else -7568640))))

def piece336 (i : ℕ) : ℤ :=
  (if Nat.ble i 15987457 then (if Nat.ble i 15552000 then (if Nat.ble i 15489792 then (if Nat.ble i 15427585 then -7713792 else 7651584) else (if Nat.ble i 15510528 then 7599744 else 7776000)) else (if Nat.ble i 15759361 then (if Nat.ble i 15697152 then 7693056 else -7817472) else (if Nat.ble i 15842304 then 7843392 else -7993728))) else (if Nat.ble i 16215552 then (if Nat.ble i 16111873 then (if Nat.ble i 16028928 then 7936704 else -8009280) else (if Nat.ble i 16174081 then -8087040 else 8030016)) else (if Nat.ble i 16402177 then (if Nat.ble i 16360705 then -8180352 else -8169984) else (if Nat.ble i 16422912 then 8211456 else -8252928))))

def piece352 (i : ℕ) : ℤ :=
  (if Nat.ble i 17791488 then (if Nat.ble i 17438977 then (if Nat.ble i 17107200 then (if Nat.ble i 17003521 then -8346240 else 8460288) else (if Nat.ble i 17190145 then -8439552 else -8563968)) else (if Nat.ble i 17604864 then (if Nat.ble i 17542656 then 8771328 else 8709120) else (if Nat.ble i 17625601 then -8657280 else 8895744))) else (if Nat.ble i 18206209 then (if Nat.ble i 17998849 then (if Nat.ble i 17998848 then 8843904 else -8937216) else (if Nat.ble i 18019584 then 8932032 else -9025344)) else (if Nat.ble i 18351360 then (if Nat.ble i 18247681 then -8968320 else 9129024) else (if Nat.ble i 18434304 then 9154944 else -9061632))))

def piece368 (i : ℕ) : ℤ :=
  (if Nat.ble i 19491841 then (if Nat.ble i 18849025 then (if Nat.ble i 18579456 then (if Nat.ble i 18475777 then -9097920 else 9165312) else (if Nat.ble i 18662400 then 9331200 else -9424512)) else (if Nat.ble i 19201537 then (if Nat.ble i 18973440 then 9346752 else -9569664) else (if Nat.ble i 19491840 then 9590400 else -9683712))) else (if Nat.ble i 19968768 then (if Nat.ble i 19678464 then (if Nat.ble i 19533312 then 9766656 else 9683712) else (if Nat.ble i 19823616 then 9834048 else 9844416)) else (if Nat.ble i 20238336 then (if Nat.ble i 20134656 then 9942912 else 9963648) else (if Nat.ble i 20259073 then -10005120 else 10082880))))

def piece384 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 21067777 then (if Nat.ble i 20901888 then (if Nat.ble i 20487168 then (if Nat.ble i 20445697 then -10145088 else 10088064) else (if Nat.ble i 20632321 then -10238400 else 10450944)) else (if Nat.ble i 20964096 then (if Nat.ble i 20901889 then -10450944 else 10342080) else (if Nat.ble i 20984833 then -10430208 else (at21067777 (address e))))) else (if Nat.ble i 21150720 then (if Nat.ble i 21109248 then (if Nat.ble i 21088512 then 10404288 else 10399104) else (if Nat.ble i 21129984 then 10440576 else 10575360)) else (if Nat.ble i 21482496 then (if Nat.ble i 21337345 then -10575360 else 10585728) else (if Nat.ble i 21606913 then -10647936 else 10679040))))

def piece400 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 22726656 then (if Nat.ble i 22208257 then (if Nat.ble i 22063104 then (if Nat.ble i 21980161 then -10927872 else 10907136) else (if Nat.ble i 22125313 then -10938240 else -10964160)) else (if Nat.ble i 22394880 then (if Nat.ble i 22228993 then (at22228993 (address e)) else 11197440) else (if Nat.ble i 22436352 then 11140416 else 11207808))) else (if Nat.ble i 23058432 then (if Nat.ble i 22913280 then (if Nat.ble i 22830336 then 11321856 else 11301120) else (if Nat.ble i 22934017 then -11389248 else 11404800)) else (if Nat.ble i 23182849 then (if Nat.ble i 23058433 then -11451456 else -11467008) else (if Nat.ble i 23203584 then 11508480 else -11544768))))

def piece416 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 23956992 then (if Nat.ble i 23473152 then (if Nat.ble i 23431680 then (if Nat.ble i 23307264 then 11529216 else 11638080) else (if Nat.ble i 23431681 then (at23431681 (address e)) else 11581056)) else (if Nat.ble i 23846400 then (if Nat.ble i 23680513 then -11762496 else 11767680) else (if Nat.ble i 23867137 then -11855808 else 11089440))) else (if Nat.ble i 24115969 then (if Nat.ble i 24053760 then (if Nat.ble i 23991553 then -11871360 else 11902464) else (if Nat.ble i 24074497 then -11897280 else -11933568)) else (if Nat.ble i 24302592 then (if Nat.ble i 24281856 then 11985408 else 12026880) else (if Nat.ble i 24344064 then 12016512 else -12130560))))

def piece432 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 24800257 then (if Nat.ble i 24613633 then (if Nat.ble i 24509952 then (if Nat.ble i 24489217 then -12120192 else 12254976) else (if Nat.ble i 24530688 then 12109824 else -12182400)) else (if Nat.ble i 24696577 then (if Nat.ble i 24675841 then -12260160 else -12208320) else (if Nat.ble i 24738049 then (at24738049 (address e)) else -12275712))) else (if Nat.ble i 25049089 then (if Nat.ble i 24924673 then (if Nat.ble i 24841728 then 12265344 else -12337920) else (if Nat.ble i 24966145 then -12420864 else -12400128)) else (if Nat.ble i 25297921 then (if Nat.ble i 25090560 then 12389760 else -12524544) else (if Nat.ble i 25318657 then -12519360 else -12664512))))

def piece448 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 26293249 then (if Nat.ble i 25961472 then (if Nat.ble i 25774848 then (if Nat.ble i 25691905 then -12705984 else 12731904) else (if Nat.ble i 25795585 then -12773376 else 12825216)) else (if Nat.ble i 26106625 then (if Nat.ble i 26044417 then (at26044417 (address e)) else -12928896) else (if Nat.ble i 26148096 then 12918528 else -13068864))) else (if Nat.ble i 26728705 then (if Nat.ble i 26542081 then (if Nat.ble i 26542080 then 13193280 else -13146624) else (if Nat.ble i 26707968 then 13198464 else -13239936)) else (if Nat.ble i 26790913 then (if Nat.ble i 26770176 then 13229568 else -13271040) else (if Nat.ble i 26915329 then -13333248 else -13364352))))

def piece464 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 27412993 then (if Nat.ble i 27164161 then (if Nat.ble i 27060481 then (if Nat.ble i 27039744 then 13442112 else -13390272) else (if Nat.ble i 27101953 then -13426560 else (at27164161 (address e)))) else (if Nat.ble i 27288577 then (if Nat.ble i 27226369 then -13488768 else -13519872) else (if Nat.ble i 27350785 then (at27350785 (address e)) else -13582080))) else (if Nat.ble i 27661825 then (if Nat.ble i 27537409 then (if Nat.ble i 27433729 then -13623552 else (at27537409 (address e))) else (if Nat.ble i 27599617 then -13675392 else -13706496)) else (if Nat.ble i 27786241 then (if Nat.ble i 27682561 then -13701312 else -13768704) else (if Nat.ble i 27869184 then 13934592 else -13830912))))

def piece480 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 28843777 then (if Nat.ble i 28512000 then (if Nat.ble i 28283905 then (if Nat.ble i 28097281 then -13970880 else (at28283905 (address e))) else (if Nat.ble i 28318465 then -14939424 else 14100480)) else (if Nat.ble i 28677889 then (if Nat.ble i 28532737 then -14141952 else -14198976) else (if Nat.ble i 28781569 then -14313024 else -14344128))) else (if Nat.ble i 29279233 then (if Nat.ble i 29154816 then (if Nat.ble i 28947456 then 14318208 else 14499648) else (if Nat.ble i 29196289 then -14489280 else -14561856)) else (if Nat.ble i 29403649 then (if Nat.ble i 29299969 then -14556672 else (at29403649 (address e))) else (if Nat.ble i 29548801 then -14681088 else -14670720))))

def piece496 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 30212353 then (if Nat.ble i 29901313 then (if Nat.ble i 29776897 then (if Nat.ble i 29611009 then -14712192 else -14810688) else (if Nat.ble i 29859840 then 14929920 else -14826240)) else (if Nat.ble i 29963521 then (if Nat.ble i 29942784 then 14815872 else -14904000) else (if Nat.ble i 30150144 then 14997312 else -14981760))) else (if Nat.ble i 30647809 then (if Nat.ble i 30523393 then (if Nat.ble i 30398977 then -15121728 else (at30523393 (address e))) else (if Nat.ble i 30647808 then 15199488 else -15199488)) else (if Nat.ble i 30917377 then (if Nat.ble i 30834433 then -15292800 else -15318720) else (if Nat.ble i 30958849 then -15401664 else (at31021057 (address e))))))

def piece512 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 32203009 then (if Nat.ble i 31746817 then (if Nat.ble i 31456513 then (if Nat.ble i 31394305 then -15619392 else (at31456513 (address e))) else (if Nat.ble i 31726080 then 15863040 else -15764544)) else (if Nat.ble i 31954177 then (if Nat.ble i 31767553 then -15806016 else -15759360) else (if Nat.ble i 31974912 then 15847488 else -16023744))) else (if Nat.ble i 33011713 then (if Nat.ble i 32742144 then (if Nat.ble i 32617728 then 16106688 else 16215552) else (if Nat.ble i 32762881 then -16257024 else -16428096)) else (if Nat.ble i 33136129 then (if Nat.ble i 33115393 then -16402176 else -16490304) else (if Nat.ble i 33384961 then -16568064 else -16630272))))

def piece528 (i : ℕ) : ℤ :=
  (if Nat.ble i 34815745 then (if Nat.ble i 33882625 then (if Nat.ble i 33716736 then (if Nat.ble i 33571585 then -16661376 else 16671744) else (if Nat.ble i 33737472 then 16713216 else -16816896)) else (if Nat.ble i 34428673 then (if Nat.ble i 34200576 then 16086816 else -16263072) else (if Nat.ble i 34629121 then -17236800 else -17330112))) else (if Nat.ble i 35914752 then (if Nat.ble i 35002369 then (if Nat.ble i 34981633 then -17335296 else -17376768) else (if Nat.ble i 35500033 then -17625600 else 17801856)) else (if Nat.ble i 36910080 then (if Nat.ble i 36288001 then -17988480 else 18299520) else (if Nat.ble i 36993025 then -18372096 else -18543168))))

def piece544 (i : ℕ) : ℤ :=
  (if Nat.ble i 38990592 then (if Nat.ble i 37594369 then (if Nat.ble i 37345537 then (if Nat.ble i 37304064 then 18480960 else -18517248) else (if Nat.ble i 37469953 then -18579456 else -18641664)) else (if Nat.ble i 38154241 then (if Nat.ble i 38092033 then -18890496 else -18921600) else (if Nat.ble i 38340865 then -19014912 else 18481824))) else (if Nat.ble i 40207105 then (if Nat.ble i 39564289 then (if Nat.ble i 39073537 then -18554400 else -19595520) else (if Nat.ble i 39979009 then -19865088 else -19948032)) else (if Nat.ble i 40766977 then (if Nat.ble i 40518145 then -20103552 else -20227968) else (if Nat.ble i 40856832 then 19414944 else -19549728))))

def piece560 (i : ℕ) : ℤ :=
  (if Nat.ble i 43068673 then (if Nat.ble i 42723072 then (if Nat.ble i 41513473 then (if Nat.ble i 41140225 then -20414592 else -20601216) else (if Nat.ble i 41803776 then 20901888 else 20348064)) else (if Nat.ble i 43006464 then (if Nat.ble i 42964993 then -21358080 else 21347712) else (if Nat.ble i 43047937 then -21384000 else -21378816))) else (if Nat.ble i 44250625 then (if Nat.ble i 43504128 then (if Nat.ble i 43379713 then -21534336 else 21596544) else (if Nat.ble i 43690752 then 21596544 else -21969792)) else (if Nat.ble i 44810497 then (if Nat.ble i 44623873 then -22156416 else -22249728) else (if Nat.ble i 45059329 then -22374144 else -22389696))))

def piece576 (i : ℕ) : ℤ :=
  (if Nat.ble i 46759680 then (if Nat.ble i 45868033 then (if Nat.ble i 45515521 then (if Nat.ble i 45370369 then -22436352 else -22540032) else (if Nat.ble i 45639936 then 22555584 else -22778496)) else (if Nat.ble i 46676737 then (if Nat.ble i 45992449 then -22840704 else -23182848) else (if Nat.ble i 46738945 then -23213952 else 23115456))) else (if Nat.ble i 48107520 then (if Nat.ble i 47236609 then (if Nat.ble i 47112192 then 23307264 else -23462784) else (if Nat.ble i 47485441 then -23587200 else 23804928)) else (if Nat.ble i 48736512 then (if Nat.ble i 48231936 then 23960448 else 23277024) else (if Nat.ble i 48874753 then -24172992 else -24302592))))

def piece592 (i : ℕ) : ℤ :=
  (if Nat.ble i 50969089 then (if Nat.ble i 50098177 then (if Nat.ble i 49289473 then (if Nat.ble i 49227264 then 24458112 else -24489216) else (if Nat.ble i 49476097 then -24582528 else -24800256)) else (if Nat.ble i 50720257 then (if Nat.ble i 50471425 then -25080192 else -25204608) else (if Nat.ble i 50761728 then 25100928 else -25329024))) else (if Nat.ble i 51404545 then (if Nat.ble i 51342336 then (if Nat.ble i 51093505 then -25391232 else 25422336) else (if Nat.ble i 51342337 then -25422336 else -25453440)) else (if Nat.ble i 51715585 then (if Nat.ble i 51466753 then -25484544 else -25702272) else (if Nat.ble i 51757056 then 25598592 else -25733376))))

def piece608 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 53726977 then (if Nat.ble i 52835329 then (if Nat.ble i 52337665 then (if Nat.ble i 52088833 then -25795584 else -25920000) else (if Nat.ble i 52710913 then -26199936 else -26168832)) else (if Nat.ble i 53084161 then (if Nat.ble i 53021953 then -26262144 else -26293248) else (if Nat.ble i 53706241 then -26604288 else -26599104))) else (if Nat.ble i 54328321 then (if Nat.ble i 54017281 then (if Nat.ble i 53830657 then -26666496 else -26759808) else (if Nat.ble i 54203905 then -26853120 else -26915328)) else (if Nat.ble i 54514945 then (if Nat.ble i 54452737 then (at54452737 (address e)) else -27101952) else (if Nat.ble i 54577152 then 27039744 else -27039744))))

def piece624 (i : ℕ) : ℤ :=
  (if Nat.ble i 56443393 then (if Nat.ble i 55572481 then (if Nat.ble i 55074817 then (if Nat.ble i 54825985 then -27164160 else -27335232) else (if Nat.ble i 55247616 then 26548128 else -27537408)) else (if Nat.ble i 55945729 then (if Nat.ble i 55634689 then -27568512 else -27817344) else (if Nat.ble i 56318977 then -27910656 else -27972864))) else (if Nat.ble i 56941057 then (if Nat.ble i 56692225 then (if Nat.ble i 56567809 then -28035072 else -28097280) else (if Nat.ble i 56927232 then 27387936 else -28315008)) else (if Nat.ble i 57314305 then (if Nat.ble i 56961793 then -28216512 else -28408320) else (if Nat.ble i 57583873 then -28527552 else -28563840))))

def piece640 (i : ℕ) : ℤ :=
  (if Nat.ble i 63915264 then (if Nat.ble i 61053696 then (if Nat.ble i 58288896 then (if Nat.ble i 57874177 then -28688256 else 28817856) else (if Nat.ble i 60486913 then -29994624 else 29388960)) else (if Nat.ble i 62125056 then (if Nat.ble i 61627392 then 30502656 else 30751488) else (if Nat.ble i 62214912 then 29938464 else 30819744))) else (if Nat.ble i 64758529 then (if Nat.ble i 64143361 then (if Nat.ble i 64115712 then 31746816 else -30996000) else (if Nat.ble i 64613376 then 31995648 else -32145984)) else (if Nat.ble i 65318401 then (if Nat.ble i 64986624 then 32182272 else -32425920) else (if Nat.ble i 65608705 then -32493312 else 32001696))))

def piece656 (i : ℕ) : ℤ :=
  (if Nat.ble i 70170624 then (if Nat.ble i 68705280 then (if Nat.ble i 67640833 then (if Nat.ble i 66604033 then -32990976 else -33571584) else (if Nat.ble i 67792897 then -32789664 else 33214752)) else (if Nat.ble i 69175296 then (if Nat.ble i 68788225 then -33287328 else 34354368) else (if Nat.ble i 69783553 then -33784992 else 34852032))) else (if Nat.ble i 71829505 then (if Nat.ble i 71041537 then (if Nat.ble i 70571520 then 34147872 else -35287488) else (if Nat.ble i 71456257 then -35417088 else -35603712)) else (if Nat.ble i 74483712 then (if Nat.ble i 72437760 then 35080992 else 36899712) else (if Nat.ble i 74732545 then -37024128 else -37184832))))

def piece672 (i : ℕ) : ℤ :=
  (if Nat.ble i 77884417 then (if Nat.ble i 76267009 then (if Nat.ble i 76142593 then (if Nat.ble i 75313153 then -37345536 else -37698048) else (if Nat.ble i 76204801 then -37729152 else -37900224)) else (if Nat.ble i 77137921 then (if Nat.ble i 76681729 then -38029824 else -38195712) else (if Nat.ble i 77386753 then -38460096 else -38708928))) else (if Nat.ble i 80372737 then (if Nat.ble i 78506497 then (if Nat.ble i 77988097 then -38683008 else -39019968) else (if Nat.ble i 80144641 then -39683520 else -39953088)) else (if Nat.ble i 80642305 then (if Nat.ble i 80441856 then 39005280 else -39932352) else (if Nat.ble i 83427840 then 40498272 else 41803776))))

def piece688 (i : ℕ) : ℤ :=
  (if Nat.ble i 97175808 then (if Nat.ble i 95268097 then (if Nat.ble i 92116224 then (if Nat.ble i 91929600 then 44671392 else 44764704) else (if Nat.ble i 94749696 then 46112544 else -46402848)) else (if Nat.ble i 96215040 then (if Nat.ble i 95910912 then 46662048 else 47609856) else (if Nat.ble i 96263425 then -46900512 else 47325600))) else (if Nat.ble i 100942848 then (if Nat.ble i 99042048 then (if Nat.ble i 98578945 then -48885120 else 48258720) else (if Nat.ble i 100908288 then 49191840 else 49787136)) else (if Nat.ble i 103182337 then (if Nat.ble i 102684672 then 50844672 else -51093504) else (if Nat.ble i 104509440 then 52254720 else -52254720))))

def piece704 (i : ℕ) : ℤ :=
  (if Nat.ble i 163897344 then (if Nat.ble i 124381440 then (if Nat.ble i 113889024 then (if Nat.ble i 106334208 then 52638336 else 55604448) else (if Nat.ble i 114296832 then 56526336 else 60772896)) else (if Nat.ble i 154441728 then (if Nat.ble i 125411328 then 62705664 else 76443264) else (if Nat.ble i 156930049 then -77594112 else 81077760))) else (if Nat.ble i 177320449 then (if Nat.ble i 170436096 then (if Nat.ble i 169440768 then 83100384 else 83598048) else (if Nat.ble i 175454209 then -86076000 else -87009120)) else (if Nat.ble i 181910016 then (if Nat.ble i 179186689 then -87942240 else 88523712) else (if Nat.ble i 184882176 then 91507968 else -91021536))))

def piece720 (i : ℕ) : ℤ :=
  (if Nat.ble i 195803137 then (if Nat.ble i 194213376 then (if Nat.ble i 192430080 then (if Nat.ble i 191649025 then -94157856 else 95219712) else (if Nat.ble i 192748033 then -94722912 else 96173568)) else (if Nat.ble i 194807809 then (if Nat.ble i 194586624 then 96360192 else -94910400) else (if Nat.ble i 194959872 then 96546816 else -95408064))) else (if Nat.ble i 201484800 then (if Nat.ble i 200441088 then (if Nat.ble i 199632385 then -98087328 else 98445024) else (if Nat.ble i 201436416 then 98942688 else 98186688)) else (if Nat.ble i 203351040 then (if Nat.ble i 202431744 then 99440352 else 99119808) else (if Nat.ble i 205369344 then 101689344 else -101607264))))

def piece736 (i : ℕ) : ℤ :=
  (if Nat.ble i 220948993 then (if Nat.ble i 210560257 then (if Nat.ble i 209018880 then (if Nat.ble i 208694017 then -102540384 else 104509440) else (if Nat.ble i 209018881 then -104509440 else -103473504)) else (if Nat.ble i 212426497 then (if Nat.ble i 210795264 then 102764160 else -104406624) else (if Nat.ble i 218585089 then -107485920 else -108667872))) else (if Nat.ble i 224895744 then (if Nat.ble i 223810561 then (if Nat.ble i 223437313 then -109912032 else -110098656) else (if Nat.ble i 224211457 then -108927936 else 109736640)) else (if Nat.ble i 226423297 then (if Nat.ble i 226029313 then -111223584 else -111311712) else (if Nat.ble i 226444033 then -111353184 else 111301344))))

def piece752 (i : ℕ) : ℤ :=
  (if Nat.ble i 239590657 then (if Nat.ble i 235484929 then (if Nat.ble i 234116353 then (if Nat.ble i 228455424 then 112296672 else -115173792) else (if Nat.ble i 234351361 then -114464448 else -115858080)) else (if Nat.ble i 237047040 then (if Nat.ble i 235961857 then -116018784 else 115843392) else (if Nat.ble i 237828097 then -116951904 else -117910944))) else (if Nat.ble i 248216833 then (if Nat.ble i 241712640 then (if Nat.ble i 239694337 then -117885024 else 118176192) else (if Nat.ble i 246730753 then -120654144 else -122146272)) else (if Nat.ble i 251188992 then (if Nat.ble i 250566912 then 122541120 else 122852160) else (if Nat.ble i 252094465 then -124022880 else 123536448))))

def piece768 (i : ℕ) : ℤ :=
  (if Nat.ble i 260354305 then (if Nat.ble i 256476672 then (if Nat.ble i 255232512 then (if Nat.ble i 252737281 then -124375392 else 124873920) else (if Nat.ble i 256227840 then 125371584 else 125496000)) else (if Nat.ble i 256677121 then (if Nat.ble i 256621825 then -125506368 else -126376416) else (if Nat.ble i 258114817 then -126252864 else -127372608))) else (if Nat.ble i 262220545 then (if Nat.ble i 261100801 then (if Nat.ble i 260478721 then -127434816 else -127745856) else (if Nat.ble i 261902593 then -128989152 else -128305728)) else (if Nat.ble i 263091457 then (if Nat.ble i 262780417 then -128585664 else -128741184) else (if Nat.ble i 264522241 then -129456576 else -129705408))))

def piece784 (i : ℕ) : ℤ :=
  (if Nat.ble i 278166529 then (if Nat.ble i 269104897 then (if Nat.ble i 268406784 then (if Nat.ble i 265766401 then -130078656 else 133332480) else (if Nat.ble i 268752385 then -131571648 else -131716800)) else (if Nat.ble i 276175873 then (if Nat.ble i 269471233 then -132695712 else -135221184) else (if Nat.ble i 277171201 then -135718848 else -136216512))) else (if Nat.ble i 285486337 then (if Nat.ble i 284159233 then (if Nat.ble i 283468033 then -139694112 else -139150656) else (if Nat.ble i 285403393 then -139772736 else -139845312)) else (if Nat.ble i 286191361 then (if Nat.ble i 286025473 then -140083776 else -140182272) else (if Nat.ble i 286212097 then -140177088 else -140203008))))

def piece800 (i : ℕ) : ℤ :=
  (if Nat.ble i 293801473 then (if Nat.ble i 289260289 then (if Nat.ble i 289135873 then (if Nat.ble i 287165953 then -140685120 else -141638976) else (if Nat.ble i 289170433 then -142467552 else -141701184)) else (if Nat.ble i 290877697 then (if Nat.ble i 289384705 then -141763392 else -142509888) else (if Nat.ble i 291250945 then -142696512 else -143971776))) else (if Nat.ble i 313189633 then (if Nat.ble i 306906625 then (if Nat.ble i 299068417 then -146574144 else -150493248) else (if Nat.ble i 312961537 then -153411840 else -153541440)) else (if Nat.ble i 330690817 then (if Nat.ble i 317855233 then -155874240 else -162229824) else (if Nat.ble i 364843009 then -179165952 else -180036864))))

def piece816 (i : ℕ) : ℤ :=
  (if Nat.ble i 530952192 then (if Nat.ble i 503781121 then (if Nat.ble i 470707200 then (if Nat.ble i 428737536 then 211942656 else 232803072) else (if Nat.ble i 481178881 then -235978272 else -247123872)) else (if Nat.ble i 520915968 then (if Nat.ble i 516146688 then 252433152 else 254973312) else (if Nat.ble i 527219712 then 257969664 else 259835904))) else (if Nat.ble i 627720193 then (if Nat.ble i 537670656 then (if Nat.ble i 534781440 then 260470080 else 263195136) else (if Nat.ble i 543891456 then 266305536 else -310376448)) else (if Nat.ble i 655589376 then (if Nat.ble i 637756416 then 310962240 else 324311040) else (if Nat.ble i 666067968 then 326553984 else -342126720))))

def piece832 (i : ℕ) : ℤ :=
  (if Nat.ble i 1009525248 then (if Nat.ble i 904255489 then (if Nat.ble i 774102529 then (if Nat.ble i 760098816 then 376565760 else -380213568) else (if Nat.ble i 864608256 then 428820480 else -448022016)) else (if Nat.ble i 983384064 then (if Nat.ble i 941580289 then -465564672 else 486466560) else (if Nat.ble i 986093568 then 482077440 else 493482240))) else (if Nat.ble i 1254928896 then (if Nat.ble i 1023708672 then (if Nat.ble i 1016243712 then 496841472 else 500573952) else (if Nat.ble i 1192402944 then 590976000 else 614188224)) else (if Nat.ble i 1317634560 then (if Nat.ble i 1276909057 then -625489344 else 645541056) else (if Nat.ble i 1502433792 then 737069760 else 941782464))))

def piece848 (i : ℕ) : ℤ :=
  (if Nat.ble i 5019828480 then (if Nat.ble i 3367650816 then (if Nat.ble i 2707902720 then (if Nat.ble i 1994125824 then 980303040 else 1291825008) else (if Nat.ble i 3308179969 then -1615194432 else 1643996736)) else (if Nat.ble i 4148651520 then (if Nat.ble i 3409454592 then 1664898624 else 2031013440) else (if Nat.ble i 4476446208 then 2193168960 else 2424107376))) else (if Nat.ble i 5330066688 then (if Nat.ble i 5098722048 then (if Nat.ble i 5051858688 then 2438313264 else 2461589424) else (if Nat.ble i 5191204608 then 2507426352 else 2574612720)) else (if Nat.ble i 8982148608 then (if Nat.ble i 5522690305 then -2667181680 else 4330616544) else (if Nat.ble i 9015879169 then -4350167136 else 4513632480))))

def piece864 (i : ℕ) : ℤ :=
  (if Nat.ble i 21260450304 then (if Nat.ble i 13029857280 then (if Nat.ble i 10875331584 then 5261132448 else 6311842848) else (if Nat.ble i 16781294593 then -8082069696 else (if Nat.ble i 17212741632 then 8289623232 else 10270849536))) else (if Nat.ble i 88229450112 then (if Nat.ble i 86167902337 then -41005533756 else 41983408812) else (if Nat.ble i 89624982912 then 42664721196 else (if Nat.ble i 100724525952 then 48034781580 else 51993788268))))

def convert (e : Row) : ℤ :=
  let i := 2 * e.1.natAbs + (if e.1 < 0 then 1 else 0)
  (if Nat.ble i 24447745 then (if Nat.ble i 7962625 then (if Nat.ble i 3483648 then (if Nat.ble i 1804032 then (if Nat.ble i 559872 then (piece0 i) else (if Nat.ble i 1244160 then (piece16 i) else (piece32 i))) else (if Nat.ble i 2363905 then (piece48 i) else (if Nat.ble i 2840832 then (piece64 i) else (piece80 i)))) else (if Nat.ble i 5391361 then (if Nat.ble i 3981313 then (piece96 i) else (if Nat.ble i 4852224 then (piece112 i e) else (piece128 i))) else (if Nat.ble i 6511104 then (if Nat.ble i 5909761 then (piece144 i e) else (piece160 i)) else (if Nat.ble i 7050241 then (piece176 i) else (piece192 i))))) else (if Nat.ble i 13644289 then (if Nat.ble i 10139905 then (if Nat.ble i 8667649 then (piece208 i) else (if Nat.ble i 9414144 then (piece224 i) else (piece240 i e))) else (if Nat.ble i 11570689 then (if Nat.ble i 11010817 then (piece256 i) else (piece272 i e)) else (if Nat.ble i 12524545 then (piece288 i) else (piece304 i)))) else (if Nat.ble i 18434305 then (if Nat.ble i 15261697 then (piece320 i) else (if Nat.ble i 16630273 then (piece336 i) else (piece352 i))) else (if Nat.ble i 21669120 then (if Nat.ble i 20321280 then (piece368 i) else (piece384 i e)) else (if Nat.ble i 23245057 then (piece400 i e) else (piece416 i e)))))) else (if Nat.ble i 66279168 then (if Nat.ble i 37241857 then (if Nat.ble i 27910657 then (if Nat.ble i 25484545 then (piece432 i e) else (if Nat.ble i 26977537 then (piece448 i e) else (piece464 i e))) else (if Nat.ble i 31021057 then (if Nat.ble i 29590273 then (piece480 i e) else (piece496 i e)) else (if Nat.ble i 33509377 then (piece512 i e) else (piece528 i)))) else (if Nat.ble i 49102849 then (if Nat.ble i 41064193 then (piece544 i) else (if Nat.ble i 45183745 then (piece560 i) else (piece576 i))) else (if Nat.ble i 54577153 then (if Nat.ble i 51964417 then (piece592 i) else (piece608 i e)) else (if Nat.ble i 57625345 then (piece624 i) else (piece640 i))))) else (if Nat.ble i 252557568 then (if Nat.ble i 104509441 then (if Nat.ble i 74836225 then (piece656 i) else (if Nat.ble i 83607552 then (piece672 i) else (piece688 i))) else (if Nat.ble i 206827777 then (if Nat.ble i 185345281 then (piece704 i) else (piece720 i)) else (if Nat.ble i 226464768 then (piece736 i) else (piece752 i)))) else (if Nat.ble i 366584833 then (if Nat.ble i 265019905 then (piece768 i) else (if Nat.ble i 286295041 then (piece784 i) else (piece800 i))) else (if Nat.ble i 1930314240 then (if Nat.ble i 697462273 then (piece816 i) else (piece832 i)) else (if Nat.ble i 9351912960 then (piece848 i) else (piece864 i)))))))

end Bilayer.Triplet.Cluster.Stamp.Below.Forward.Proofs
