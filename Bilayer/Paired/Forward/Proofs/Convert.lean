module

public import Bilayer.Contour.Column.Retag
public import Bilayer.Contour.Forward.Rows
public import Bilayer.Paired.Forward.Rows

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Paired.Forward.Proofs
open Diagram Diagram.Compact Diagram.Weighted Packets.Folio
open Long (lo hi)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def address (e : Row) : ℕ :=
  e.2.foldl (fun k p => 16777216 * k + p.1 * 4096 + p.2) 0

def at4644864 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625321501436064 then 2312064 else (if Nat.ble k 621912466539554849 then (if Nat.ble k 604183942127827105 then (if Nat.ble k 603906797585176672 then (if Nat.ble k 603629790381607073 then 2312064 else (if Nat.ble k 603629791505426594 then 2312064 else (if Nat.ble k 603906728848922658 then (if Nat.ble k 603629791505684705 then 2312064 else 2296512) else 2296512))) else (if Nat.ble k 604179612800264226 then (if Nat.ble k 604179475361302560 then (if Nat.ble k 603906866287880287 then 2296512 else 2312064) else 2312064) else 2312064)) else 2312064) else 2312064))

def at5577984 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069714847779 then 2763072 else (if Nat.ble k 603898136750069794 then (if Nat.ble k 585896866882390241 then (if Nat.ble k 585888069714851874 then 2763072 else (if Nat.ble k 585888138434328611 then 2763072 else 2778624)) else (if Nat.ble k 585896866882398433 then 2778624 else 2763072)) else 2763072))

def at9745921 (k : ℕ) : ℤ :=
  (if Nat.ble k 604188341247813727 then (if Nat.ble k 603348245661751457 then -4862592 else -4847040) else -4862592)

def at11529216 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892537555093664 then (if Nat.ble k 585888069698848929 then (if Nat.ble k 585888001012402273 then (if Nat.ble k 585887998848141473 then 5743872 else (if Nat.ble k 585887999904847970 then 5743872 else (if Nat.ble k 585887999904848033 then 5743872 else 5712768))) else (if Nat.ble k 585888067584403552 then (if Nat.ble k 585888001012410465 then 5712768 else 5743872) else 5743872)) else (if Nat.ble k 585888138417801313 then (if Nat.ble k 585888070788589602 then 5743872 else (if Nat.ble k 585888070789105824 then 5743872 else (if Nat.ble k 585888070789114018 then 5743872 else 5712768))) else (if Nat.ble k 585892399059441826 then (if Nat.ble k 585888138417809505 then 5712768 else 5743872) else 5743872))) else 5743872)

def at21067777 (k : ℕ) : ℤ :=
  (if Nat.ble k 585896797105690785 then -10492416 else -10507968)

def at22228993 (k : ℕ) : ℤ :=
  (if Nat.ble k 603625391294642338 then (if Nat.ble k 585888068624578656 then (if Nat.ble k 550140815335364705 then -11062656 else (if Nat.ble k 585047904302012513 then -11062656 else (if Nat.ble k 585048042831738976 then -11062656 else -11093760))) else (if Nat.ble k 585892536514914465 then -11093760 else -11062656)) else -11062656)

def at23431681 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892331363104865 then (if Nat.ble k 585892261586405473 then -11674368 else -11689920) else (if Nat.ble k 585892536481106018 then -11674368 else -11689920))

def at24738049 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902397390919713 then (if Nat.ble k 603898067996776481 then (if Nat.ble k 603893600190076961 then -12343104 else (if Nat.ble k 603893671057041313 then -12343104 else -12327552)) else -12327552) else (if Nat.ble k 603906867345361059 then -12327552 else (if Nat.ble k 603906867345373409 then -12327552 else -12343104)))

def at26044417 (k : ℕ) : ℤ :=
  (if Nat.ble k 604183942127818977 then (if Nat.ble k 603616594127886434 then (if Nat.ble k 585896865825175714 then (if Nat.ble k 567878068195432609 then -12980736 else (if Nat.ble k 585892605251164259 then -12996288 else -12980736)) else -12980736) else -12980736) else -12980736)

def at27164161 (k : ℕ) : ℤ :=
  (if Nat.ble k 585883740388067362 then (if Nat.ble k 585883602949113952 then (if Nat.ble k 585883533122074721 then -13556160 else (if Nat.ble k 585883533139114081 then -13556160 else (if Nat.ble k 585883602949113890 then -13556160 else -13540608))) else -13556160) else (if Nat.ble k 603898000384854050 then (if Nat.ble k 585883808067106913 then (if Nat.ble k 585883740388075618 then -13540608 else -13556160) else -13556160) else -13556160))

def at27350785 (k : ℕ) : ℤ :=
  (if Nat.ble k 603898137857366050 then (if Nat.ble k 603898069104072735 then (if Nat.ble k 603898000351299617 then -13633920 else -13649472) else (if Nat.ble k 603898069104072739 then -13649472 else (if Nat.ble k 603898069121112099 then -13649472 else -13633920))) else (if Nat.ble k 603906866288146658 then (if Nat.ble k 603906866237802721 then -13649472 else -13633920) else -13649472))

def at27537409 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069748922466 then -13727232 else -13742784)

def at28283905 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902469298329634 then (if Nat.ble k 603902400562071585 then (if Nat.ble k 603898069087557728 then -14116032 else (if Nat.ble k 603898069121112162 then -14116032 else -14100480)) else -14100480) else (if Nat.ble k 603902538034583586 then -14100480 else (if Nat.ble k 603902538034583650 then -14100480 else -14116032)))

def at29403649 (k : ℕ) : ℤ :=
  (if Nat.ble k 603906659038918750 then (if Nat.ble k 585892399075956834 then -14660352 else (if Nat.ble k 585892536447797345 then -14660352 else -14675904)) else -14675904)

def at30523393 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902398381033505 then (if Nat.ble k 585888000995367073 then -15235776 else (if Nat.ble k 585888070788589665 then -15235776 else -15220224)) else -15220224)

def at31021057 (k : ℕ) : ℤ :=
  (if Nat.ble k 585892330339698785 then (if Nat.ble k 585883670578333793 then -15484608 else (if Nat.ble k 585883670611892322 then -15484608 else -15469056)) else -15469056)

def at31456513 (k : ℕ) : ℤ :=
  (if Nat.ble k 603902467150850209 then (if Nat.ble k 603893737629296673 then -15702336 else -15686784) else (if Nat.ble k 603902468241365153 then -15686784 else -15702336))

def at54452737 (k : ℕ) : ℤ :=
  (if Nat.ble k 585888069698590882 then (if Nat.ble k 585887999938926690 then -27174528 else -27143424) else (if Nat.ble k 585888069732145312 then -27143424 else -27174528))

def piece0 (i : ℕ) : ℤ :=
  (if Nat.ble i 248833 then (if Nat.ble i 145152 then (if Nat.ble i 124416 then (if Nat.ble i 41472 then -5184 else 62208) else (if Nat.ble i 124417 then -62208 else 67392)) else (if Nat.ble i 186625 then (if Nat.ble i 186624 then 93312 else -93312) else (if Nat.ble i 248832 then 124416 else -124416))) else (if Nat.ble i 373248 then (if Nat.ble i 311040 then (if Nat.ble i 269569 then -129600 else 155520) else (if Nat.ble i 331777 then -191808 else 186624)) else (if Nat.ble i 497664 then (if Nat.ble i 373249 then -186624 else 248832) else (if Nat.ble i 497665 then -248832 else 279936))))

def piece16 (i : ℕ) : ℤ :=
  (if Nat.ble i 808705 then (if Nat.ble i 746496 then (if Nat.ble i 622080 then (if Nat.ble i 559873 then -279936 else 311040) else (if Nat.ble i 622081 then -311040 else 373248)) else (if Nat.ble i 767233 then (if Nat.ble i 746497 then -373248 else -378432) else (if Nat.ble i 808704 then 404352 else -404352))) else (if Nat.ble i 995328 then (if Nat.ble i 933120 then (if Nat.ble i 870913 then -435456 else 466560) else (if Nat.ble i 974593 then -492480 else 497664)) else (if Nat.ble i 1119744 then (if Nat.ble i 995329 then -497664 else 559872) else (if Nat.ble i 1119745 then -559872 else 622080))))

def piece32 (i : ℕ) : ℤ :=
  (if Nat.ble i 1492993 then (if Nat.ble i 1368576 then (if Nat.ble i 1306368 then (if Nat.ble i 1244161 then -622080 else 653184) else (if Nat.ble i 1306369 then -653184 else 684288)) else (if Nat.ble i 1396224 then (if Nat.ble i 1368577 then -684288 else 394848) else (if Nat.ble i 1492992 then 746496 else -746496))) else (if Nat.ble i 1679616 then (if Nat.ble i 1617409 then (if Nat.ble i 1617408 then 808704 else -808704) else (if Nat.ble i 1658880 then 819072 else 839808)) else (if Nat.ble i 1741824 then (if Nat.ble i 1679617 then -839808 else 870912) else (if Nat.ble i 1741825 then -870912 else 902016))))

def piece48 (i : ℕ) : ℤ :=
  (if Nat.ble i 2032128 then (if Nat.ble i 1928449 then (if Nat.ble i 1866240 then (if Nat.ble i 1804033 then -902016 else 933120) else (if Nat.ble i 1866241 then -933120 else -964224)) else (if Nat.ble i 1990656 then (if Nat.ble i 1949185 then -1000512 else 995328) else (if Nat.ble i 1990657 then -995328 else 990144))) else (if Nat.ble i 2239488 then (if Nat.ble i 2115073 then (if Nat.ble i 2115072 then 1057536 else -1057536) else (if Nat.ble i 2177281 then -1088640 else 1119744)) else (if Nat.ble i 2301697 then (if Nat.ble i 2239489 then -1119744 else -1150848) else (if Nat.ble i 2363904 then 1181952 else -1181952))))

def piece64 (i : ℕ) : ℤ :=
  (if Nat.ble i 2654208 then (if Nat.ble i 2488321 then (if Nat.ble i 2426113 then (if Nat.ble i 2405376 then 1192320 else -1213056) else (if Nat.ble i 2488320 then 1244160 else -1244160)) else (if Nat.ble i 2612736 then (if Nat.ble i 2550529 then -1275264 else 1306368) else (if Nat.ble i 2612737 then -1306368 else 1316736))) else (if Nat.ble i 2799360 then (if Nat.ble i 2737153 then (if Nat.ble i 2737152 then 1368576 else -1368576) else (if Nat.ble i 2757889 then -1373760 else 1399680)) else (if Nat.ble i 2820096 then (if Nat.ble i 2799361 then -1399680 else 1404864) else (if Nat.ble i 2820097 then -1420416 else 1394496))))

def piece80 (i : ℕ) : ℤ :=
  (if Nat.ble i 3110401 then (if Nat.ble i 2965249 then (if Nat.ble i 2861569 then (if Nat.ble i 2861568 then 1430784 else -1430784) else (if Nat.ble i 2944513 then -1467072 else -1456704)) else (if Nat.ble i 2985985 then (if Nat.ble i 2985984 then 1492992 else -1492992) else (if Nat.ble i 3110400 then 1555200 else -1555200))) else (if Nat.ble i 3234816 then (if Nat.ble i 3172608 then (if Nat.ble i 3151872 then 1565568 else 1586304) else (if Nat.ble i 3172609 then -1586304 else 1617408)) else (if Nat.ble i 3359232 then (if Nat.ble i 3234817 then -1617408 else 1679616) else (if Nat.ble i 3359233 then -1679616 else 1741824))))

def piece96 (i : ℕ) : ℤ :=
  (if Nat.ble i 3753217 then (if Nat.ble i 3608065 then (if Nat.ble i 3545857 then (if Nat.ble i 3483649 then -1741824 else -1772928) else (if Nat.ble i 3608064 then 1804032 else -1804032)) else (if Nat.ble i 3732480 then (if Nat.ble i 3649536 then 1814400 else 1866240) else (if Nat.ble i 3732481 then -1866240 else -1871424))) else (if Nat.ble i 3856897 then (if Nat.ble i 3794689 then (if Nat.ble i 3794688 then 1897344 else -1897344) else (if Nat.ble i 3815425 then -1918080 else -1928448)) else (if Nat.ble i 3939841 then (if Nat.ble i 3939840 then 1964736 else -1964736) else (if Nat.ble i 3981312 then 1990656 else -1990656))))

def piece112 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 4354561 then (if Nat.ble i 4147201 then (if Nat.ble i 4043521 then (if Nat.ble i 4022784 then 1985472 else -2021760) else (if Nat.ble i 4105728 then 2052864 else -2047680)) else (if Nat.ble i 4230145 then (if Nat.ble i 4167937 then -2083968 else -2115072) else (if Nat.ble i 4292353 then -2146176 else -2177280))) else (if Nat.ble i 4644864 then (if Nat.ble i 4541185 then (if Nat.ble i 4478977 then -2239488 else -2270592) else (if Nat.ble i 4603392 then 2301696 else (at4644864 (address e)))) else (if Nat.ble i 4665601 then (if Nat.ble i 4665600 then 2332800 else -2332800) else (if Nat.ble i 4769281 then -2358720 else 2426112))))

def piece128 (i : ℕ) : ℤ :=
  (if Nat.ble i 5038849 then (if Nat.ble i 4955905 then (if Nat.ble i 4914433 then (if Nat.ble i 4852225 then -2426112 else -2457216) else (if Nat.ble i 4935169 then -2462400 else -2452032)) else (if Nat.ble i 4976641 then (if Nat.ble i 4976640 then 2488320 else -2488320) else (if Nat.ble i 5038848 then 2519424 else -2519424))) else (if Nat.ble i 5225473 then (if Nat.ble i 5101057 then (if Nat.ble i 5101056 then 2550528 else -2550528) else (if Nat.ble i 5225472 then 2612736 else -2612736)) else (if Nat.ble i 5308416 then (if Nat.ble i 5287681 then -2643840 else 2633472) else (if Nat.ble i 5349889 then -2674944 else -2669760))))

def piece144 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 5640192 then (if Nat.ble i 5557248 then (if Nat.ble i 5474304 then (if Nat.ble i 5412097 then -2706048 else 2737152) else (if Nat.ble i 5474305 then -2737152 else 2757888)) else (if Nat.ble i 5598720 then (if Nat.ble i 5577984 then (at5577984 (address e)) else 2799360) else (if Nat.ble i 5598721 then -2799360 else 2809728))) else (if Nat.ble i 5757697 then (if Nat.ble i 5723137 then (if Nat.ble i 5723136 then 2861568 else -2861568) else (if Nat.ble i 5743872 then 2851200 else -3135456)) else (if Nat.ble i 5806080 then (if Nat.ble i 5785345 then -2892672 else 2897856) else (if Nat.ble i 5847553 then -2923776 else -2954880))))

def piece160 (i : ℕ) : ℤ :=
  (if Nat.ble i 6158593 then (if Nat.ble i 6013440 then (if Nat.ble i 5951232 then (if Nat.ble i 5930497 then -2960064 else 2949696) else (if Nat.ble i 5971969 then -2985984 else 2980800)) else (if Nat.ble i 6137857 then (if Nat.ble i 6137856 then 3043008 else -3043008) else (if Nat.ble i 6158592 then 3079296 else -3079296))) else (if Nat.ble i 6345216 then (if Nat.ble i 6220800 then (if Nat.ble i 6200064 then 3074112 else 3110400) else (if Nat.ble i 6220801 then -3110400 else 3172608)) else (if Nat.ble i 6469632 then (if Nat.ble i 6345217 then -3172608 else 3234816) else (if Nat.ble i 6469633 then -3234816 else 3229632))))

def piece176 (i : ℕ) : ℤ :=
  (if Nat.ble i 6842880 then (if Nat.ble i 6656257 then (if Nat.ble i 6552576 then (if Nat.ble i 6531841 then -3265920 else 3255552) else (if Nat.ble i 6656256 then 3328128 else -3328128)) else (if Nat.ble i 6718465 then (if Nat.ble i 6718464 then 3359232 else -3359232) else (if Nat.ble i 6759937 then -3354048 else 3421440))) else (if Nat.ble i 6946560 then (if Nat.ble i 6905089 then (if Nat.ble i 6842881 then -3421440 else -3452544) else (if Nat.ble i 6925824 then 3457728 else 3447360)) else (if Nat.ble i 6967297 then (if Nat.ble i 6967296 then 3483648 else -3483648) else (if Nat.ble i 7008768 then 3478464 else -3504384))))

def piece192 (i : ℕ) : ℤ :=
  (if Nat.ble i 7464961 then (if Nat.ble i 7278337 then (if Nat.ble i 7091713 then (if Nat.ble i 7070976 then 3509568 else -3545856) else (if Nat.ble i 7153920 then 3576960 else -3639168)) else (if Nat.ble i 7382017 then (if Nat.ble i 7299072 then 3628800 else -3665088) else (if Nat.ble i 7464960 then 3732480 else -3732480))) else (if Nat.ble i 7713792 then (if Nat.ble i 7630848 then (if Nat.ble i 7527169 then -3763584 else 3789504) else (if Nat.ble i 7693056 then 3820608 else 3856896)) else (if Nat.ble i 7776001 then (if Nat.ble i 7713793 then -3856896 else -3888000) else (if Nat.ble i 7900417 then -3950208 else -3981312))))

def piece208 (i : ℕ) : ℤ :=
  (if Nat.ble i 8315137 then (if Nat.ble i 8149249 then (if Nat.ble i 8087040 then (if Nat.ble i 8004096 then 3976128 else 4043520) else (if Nat.ble i 8087041 then -4043520 else -4074624)) else (if Nat.ble i 8211457 then (if Nat.ble i 8190720 then 4069440 else -4105728) else (if Nat.ble i 8294400 then 4126464 else -4131648))) else (if Nat.ble i 8522496 then (if Nat.ble i 8398080 then (if Nat.ble i 8335873 then -4167936 else 4199040) else (if Nat.ble i 8460289 then -4230144 else 4261248)) else (if Nat.ble i 8543232 then (if Nat.ble i 8522497 then -4261248 else 4250880) else (if Nat.ble i 8543233 then -4250880 else -4313088))))

def piece224 (i : ℕ) : ℤ :=
  (if Nat.ble i 9020160 then (if Nat.ble i 8771329 then (if Nat.ble i 8709121 then (if Nat.ble i 8709120 then 4354560 else -4354560) else (if Nat.ble i 8750593 then -4364928 else -4385664)) else (if Nat.ble i 8833537 then (if Nat.ble i 8812800 then 4380480 else -4416768) else (if Nat.ble i 8999424 then 4473792 else 4510080))) else (if Nat.ble i 9289728 then (if Nat.ble i 9123841 then (if Nat.ble i 9082368 then 4541184 else -4536000) else (if Nat.ble i 9248256 then 4598208 else 4624128)) else (if Nat.ble i 9331201 then (if Nat.ble i 9331200 then 4665600 else -4665600) else (if Nat.ble i 9393409 then -4696704 else 4686336))))

def piece240 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 9704448 then (if Nat.ble i 9538560 then (if Nat.ble i 9517824 then (if Nat.ble i 9455617 then -4727808 else 4758912) else (if Nat.ble i 9517825 then -4758912 else 4748544)) else (if Nat.ble i 9621504 then (if Nat.ble i 9580033 then -4790016 else 4784832) else (if Nat.ble i 9683712 then 4815936 else 4852224))) else (if Nat.ble i 9994753 then (if Nat.ble i 9953280 then (if Nat.ble i 9745921 then (at9745921 (address e)) else 4976640) else (if Nat.ble i 9953281 then -4976640 else -4987008)) else (if Nat.ble i 10077696 then (if Nat.ble i 10036225 then -4997376 else 5038848) else (if Nat.ble i 10077697 then -5038848 else -5069952))))

def piece256 (i : ℕ) : ℤ :=
  (if Nat.ble i 10450945 then (if Nat.ble i 10264321 then (if Nat.ble i 10202113 then (if Nat.ble i 10160640 then 5028480 else -5101056) else (if Nat.ble i 10243584 then 5095872 else -5132160)) else (if Nat.ble i 10388737 then (if Nat.ble i 10368001 then -5158080 else -5194368) else (if Nat.ble i 10409472 then 5184000 else -5225472))) else (if Nat.ble i 10699777 then (if Nat.ble i 10658305 then (if Nat.ble i 10575361 then -5287680 else -5308416) else (if Nat.ble i 10699776 then 5349888 else -5349888)) else (if Nat.ble i 10990080 then (if Nat.ble i 10741249 then -5360256 else 5469120) else (if Nat.ble i 10990081 then -5484672 else -5505408))))

def piece272 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 11238912 then (if Nat.ble i 11135233 then (if Nat.ble i 11052288 then (if Nat.ble i 11031553 then -5495040 else 5500224) else (if Nat.ble i 11073025 then -5536512 else -5567616)) else (if Nat.ble i 11176704 then (if Nat.ble i 11155969 then -5557248 else 5562432) else (if Nat.ble i 11197441 then -5598720 else 5593536))) else (if Nat.ble i 11446273 then (if Nat.ble i 11384064 then (if Nat.ble i 11238913 then -5609088 else 5692032) else (if Nat.ble i 11384065 then -5692032 else -5723136)) else (if Nat.ble i 11529217 then (if Nat.ble i 11529216 then (at11529216 (address e)) else -5743872) else (if Nat.ble i 11570688 then 5785344 else -5785344))))

def piece288 (i : ℕ) : ℤ :=
  (if Nat.ble i 12026881 then (if Nat.ble i 11778049 then (if Nat.ble i 11736577 then (if Nat.ble i 11653633 then -5806080 else -5842368) else (if Nat.ble i 11757313 then -5878656 else -5868288)) else (if Nat.ble i 11943937 then (if Nat.ble i 11798784 then 5873472 else -5971968) else (if Nat.ble i 11985409 then -5982336 else -5992704))) else (if Nat.ble i 12358657 then (if Nat.ble i 12275713 then (if Nat.ble i 12068353 then -6034176 else -6117120) else (if Nat.ble i 12317185 then -6158592 else -6153408)) else (if Nat.ble i 12379393 then (if Nat.ble i 12379392 then 6189696 else -6189696) else (if Nat.ble i 12503809 then -6251904 else -6241536))))

def piece304 (i : ℕ) : ℤ :=
  (if Nat.ble i 13042944 then (if Nat.ble i 12752641 then (if Nat.ble i 12669696 then (if Nat.ble i 12607488 then 6277824 else 6308928) else (if Nat.ble i 12690433 then -6345216 else -6376320)) else (if Nat.ble i 12980736 then (if Nat.ble i 12897793 then -6428160 else 6464448) else (if Nat.ble i 13001473 then -6500736 else 6495552))) else (if Nat.ble i 13436929 then (if Nat.ble i 13188096 then (if Nat.ble i 13167360 then 6557760 else 6594048) else (if Nat.ble i 13229569 then -6604416 else -6718464)) else (if Nat.ble i 13602816 then (if Nat.ble i 13519873 then -6739200 else 6775488) else (if Nat.ble i 13623553 then -6811776 else -6801408))))

def piece320 (i : ℕ) : ℤ :=
  (if Nat.ble i 14432257 then (if Nat.ble i 14141953 then (if Nat.ble i 14017537 then (if Nat.ble i 13976065 then -6977664 else -6988032) else (if Nat.ble i 14121217 then -7045056 else -7050240)) else (if Nat.ble i 14266369 then (if Nat.ble i 14224896 then 7086528 else -7112448) else (if Nat.ble i 14307841 then -7138368 else -7216128))) else (if Nat.ble i 15137281 then (if Nat.ble i 14764033 then (if Nat.ble i 14515201 then -7236864 else -7361280) else (if Nat.ble i 14929920 then 7464960 else -7547904)) else (if Nat.ble i 15178753 then (if Nat.ble i 15178752 then 7558272 else -7589376) else (if Nat.ble i 15261696 then 7610112 else -7610112))))

def piece336 (i : ℕ) : ℤ :=
  (if Nat.ble i 15987457 then (if Nat.ble i 15552000 then (if Nat.ble i 15489792 then (if Nat.ble i 15427585 then -7713792 else 7713792) else (if Nat.ble i 15510528 then 7703424 else 7776000)) else (if Nat.ble i 15759361 then (if Nat.ble i 15697152 then 7796736 else -7858944) else (if Nat.ble i 15842304 then 7895232 else -7993728))) else (if Nat.ble i 16215552 then (if Nat.ble i 16111873 then (if Nat.ble i 16028928 then 7988544 else -8040384) else (if Nat.ble i 16174081 then -8087040 else 8081856)) else (if Nat.ble i 16402177 then (if Nat.ble i 16360705 then -8180352 else -8190720) else (if Nat.ble i 16422912 then 8211456 else -8294400))))

def piece352 (i : ℕ) : ℤ :=
  (if Nat.ble i 17791488 then (if Nat.ble i 17438977 then (if Nat.ble i 17107200 then (if Nat.ble i 17003521 then -8449920 else 8522496) else (if Nat.ble i 17190145 then -8543232 else -8667648)) else (if Nat.ble i 17604864 then 8771328 else (if Nat.ble i 17625601 then -8760960 else 8895744))) else (if Nat.ble i 18206209 then (if Nat.ble i 17998849 then (if Nat.ble i 17998848 then 8947584 else -8978688) else (if Nat.ble i 18019584 then 8983872 else -9077184)) else (if Nat.ble i 18351360 then (if Nat.ble i 18247681 then -9072000 else 9160128) else (if Nat.ble i 18434304 then 9196416 else -9165312))))

def piece368 (i : ℕ) : ℤ :=
  (if Nat.ble i 19491841 then (if Nat.ble i 18849025 then (if Nat.ble i 18579456 then (if Nat.ble i 18475777 then -9191232 else 9248256) else (if Nat.ble i 18662400 then 9331200 else -9424512)) else (if Nat.ble i 19201537 then (if Nat.ble i 18973440 then 9440064 else -9590400) else (if Nat.ble i 19491840 then 9694080 else -9725184))) else (if Nat.ble i 19968768 then (if Nat.ble i 19678464 then (if Nat.ble i 19533312 then 9766656 else 9787392) else (if Nat.ble i 19823616 then 9885888 else 9937728)) else (if Nat.ble i 20238336 then (if Nat.ble i 20134656 then 10025856 else 10067328) else (if Nat.ble i 20259073 then -10088064 else 10134720))))

def piece384 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 21067777 then (if Nat.ble i 20901888 then (if Nat.ble i 20487168 then (if Nat.ble i 20445697 then -10196928 else 10191744) else (if Nat.ble i 20632321 then -10290240 else 10450944)) else (if Nat.ble i 20964096 then (if Nat.ble i 20901889 then -10450944 else 10435392) else (if Nat.ble i 20984833 then -10471680 else (at21067777 (address e))))) else (if Nat.ble i 21150720 then (if Nat.ble i 21109248 then (if Nat.ble i 21088512 then 10497600 else 10502784) else (if Nat.ble i 21129984 then 10523520 else 10575360)) else (if Nat.ble i 21482496 then (if Nat.ble i 21337345 then -10637568 else 10689408) else (if Nat.ble i 21606913 then -10751616 else 10782720))))

def piece400 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 22726656 then (if Nat.ble i 22208257 then (if Nat.ble i 22063104 then (if Nat.ble i 21980161 then -10969344 else 10990080) else (if Nat.ble i 22125313 then -11021184 else -11057472)) else (if Nat.ble i 22394880 then (if Nat.ble i 22228993 then (at22228993 (address e)) else 11197440) else (if Nat.ble i 22436352 then 11192256 else 11311488))) else (if Nat.ble i 23058432 then (if Nat.ble i 22913280 then (if Nat.ble i 22830336 then 11384064 else 11404800) else (if Nat.ble i 22934017 then -11441088 else 11487744)) else (if Nat.ble i 23182849 then (if Nat.ble i 23058433 then -11503296 else -11549952) else (if Nat.ble i 23203584 then 11570688 else -11596608))))

def piece416 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 23956992 then (if Nat.ble i 23473152 then (if Nat.ble i 23431680 then (if Nat.ble i 23307264 then 11612160 else 11689920) else (if Nat.ble i 23431681 then (at23431681 (address e)) else 11684736)) else (if Nat.ble i 23846400 then (if Nat.ble i 23680513 then -11814336 else 11871360) else (if Nat.ble i 23867137 then -11907648 else 11680416))) else (if Nat.ble i 24115969 then (if Nat.ble i 24053760 then (if Nat.ble i 23991553 then -11954304 else 11985408) else (if Nat.ble i 24074497 then -11990592 else -12016512)) else (if Nat.ble i 24302592 then (if Nat.ble i 24281856 then 12089088 else 12109824) else (if Nat.ble i 24344064 then 12120192 else -12192768))))

def piece432 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 24800257 then (if Nat.ble i 24613633 then (if Nat.ble i 24509952 then (if Nat.ble i 24489217 then -12203136 else 12254976) else (if Nat.ble i 24530688 then 12213504 else -12265344)) else (if Nat.ble i 24696577 then (if Nat.ble i 24675841 then -12312000 else -12301632) else (if Nat.ble i 24738049 then (at24738049 (address e)) else -12358656))) else (if Nat.ble i 25049089 then (if Nat.ble i 24924673 then (if Nat.ble i 24841728 then 12369024 else -12420864) else (if Nat.ble i 24966145 then -12462336 else -12483072)) else (if Nat.ble i 25297921 then (if Nat.ble i 25090560 then 12493440 else -12607488) else (if Nat.ble i 25318657 then -12612672 else -12716352))))

def piece448 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 26293249 then (if Nat.ble i 25961472 then (if Nat.ble i 25774848 then (if Nat.ble i 25691905 then -12799296 else 12835584) else (if Nat.ble i 25795585 then -12856320 else 12928896)) else (if Nat.ble i 26106625 then (if Nat.ble i 26044417 then (at26044417 (address e)) else -13011840) else (if Nat.ble i 26148096 then 13022208 else -13120704))) else (if Nat.ble i 26728705 then (if Nat.ble i 26542081 then (if Nat.ble i 26542080 then 13245120 else -13229568) else (if Nat.ble i 26707968 then 13302144 else -13322880)) else (if Nat.ble i 26790913 then (if Nat.ble i 26770176 then 13333248 else -13353984) else (if Nat.ble i 26915329 then -13416192 else -13447296))))

def piece464 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 27412993 then (if Nat.ble i 27164161 then (if Nat.ble i 27060481 then (if Nat.ble i 27039744 then 13493952 else -13483584) else (if Nat.ble i 27101953 then -13509504 else (at27164161 (address e)))) else (if Nat.ble i 27288577 then (if Nat.ble i 27226369 then -13571712 else -13602816) else (if Nat.ble i 27350785 then (at27350785 (address e)) else -13665024))) else (if Nat.ble i 27661825 then (if Nat.ble i 27537409 then (if Nat.ble i 27433729 then -13685760 else (at27537409 (address e))) else (if Nat.ble i 27599617 then -13758336 else -13789440)) else (if Nat.ble i 27786241 then (if Nat.ble i 27682561 then -13794624 else -13851648) else (if Nat.ble i 27869184 then 13934592 else -13913856))))

def piece480 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 28843777 then (if Nat.ble i 28512000 then (if Nat.ble i 28283905 then (if Nat.ble i 28097281 then -14022720 else (at28283905 (address e))) else (if Nat.ble i 28318465 then -14421024 else 14204160)) else (if Nat.ble i 28677889 then (if Nat.ble i 28532737 then -14224896 else -14292288) else (if Nat.ble i 28781569 then -14364864 else -14395968))) else (if Nat.ble i 29279233 then (if Nat.ble i 29154816 then (if Nat.ble i 28947456 then 14421888 else 14551488) else (if Nat.ble i 29196289 then -14561856 else -14613696)) else (if Nat.ble i 29403649 then (if Nat.ble i 29299969 then -14618880 else (at29403649 (address e))) else (if Nat.ble i 29548801 then -14743296 else -14753664))))

def piece496 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 30212353 then (if Nat.ble i 29901313 then (if Nat.ble i 29776897 then (if Nat.ble i 29611009 then -14774400 else -14862528) else (if Nat.ble i 29859840 then 14929920 else -14909184)) else (if Nat.ble i 29963521 then (if Nat.ble i 29942784 then 14919552 else -14955840) else (if Nat.ble i 30150144 then 15049152 else -15064704))) else (if Nat.ble i 30647809 then (if Nat.ble i 30523393 then (if Nat.ble i 30398977 then -15173568 else (at30523393 (address e))) else (if Nat.ble i 30647808 then 15282432 else -15282432)) else (if Nat.ble i 30917377 then (if Nat.ble i 30834433 then -15375744 else -15412032) else (if Nat.ble i 30958849 then -15453504 else (at31021057 (address e))))))

def piece512 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 32203009 then (if Nat.ble i 31746817 then (if Nat.ble i 31456513 then (if Nat.ble i 31394305 then -15671232 else (at31456513 (address e))) else (if Nat.ble i 31726080 then 15863040 else -15837120)) else (if Nat.ble i 31954177 then (if Nat.ble i 31767553 then -15857856 else -15904512) else (if Nat.ble i 31974912 then 15940800 else -16075584))) else (if Nat.ble i 33011713 then (if Nat.ble i 32742144 then (if Nat.ble i 32617728 then 16241472 else 16319232) else (if Nat.ble i 32762881 then -16339968 else -16479936)) else (if Nat.ble i 33136129 then (if Nat.ble i 33115393 then -16505856 else -16542144) else (if Nat.ble i 33384961 then -16651008 else -16713216))))

def piece528 (i : ℕ) : ℤ :=
  (if Nat.ble i 34815745 then (if Nat.ble i 33882625 then (if Nat.ble i 33716736 then (if Nat.ble i 33571585 then -16744320 else 16796160) else (if Nat.ble i 33737472 then 16816896 else -16899840)) else (if Nat.ble i 34428673 then (if Nat.ble i 34200576 then 16760736 else -16895520) else (if Nat.ble i 34629121 then -17288640 else -17381952))) else (if Nat.ble i 35914752 then (if Nat.ble i 35002369 then (if Nat.ble i 34981633 then -17438976 else -17459712) else (if Nat.ble i 35500033 then -17708544 else 17905536)) else (if Nat.ble i 36910080 then (if Nat.ble i 36288001 then -18092160 else 18403200) else (if Nat.ble i 36993025 then -18455040 else -18595008))))

def piece544 (i : ℕ) : ℤ :=
  (if Nat.ble i 38990592 then (if Nat.ble i 37594369 then (if Nat.ble i 37345537 then (if Nat.ble i 37304064 then 18595008 else -18620928) else (if Nat.ble i 37469953 then -18683136 else -18745344)) else (if Nat.ble i 38154241 then (if Nat.ble i 38092033 then -18994176 else -19025280) else (if Nat.ble i 38340865 then -19118592 else 19155744))) else (if Nat.ble i 40207105 then (if Nat.ble i 39564289 then (if Nat.ble i 39073537 then -19207584 else -19719936) else (if Nat.ble i 39979009 then -19948032 else -20051712)) else (if Nat.ble i 40766977 then (if Nat.ble i 40518145 then -20207232 else -20331648) else (if Nat.ble i 40856832 then 20088864 else -20202912))))

def piece560 (i : ℕ) : ℤ :=
  (if Nat.ble i 43068673 then (if Nat.ble i 42723072 then (if Nat.ble i 41513473 then (if Nat.ble i 41140225 then -20518272 else -20704896) else (if Nat.ble i 41803776 then 20901888 else 21021984)) else (if Nat.ble i 43006464 then (if Nat.ble i 42964993 then -21441024 else 21451392) else (if Nat.ble i 43047937 then -21477312 else -21482496))) else (if Nat.ble i 44250625 then (if Nat.ble i 43504128 then (if Nat.ble i 43379713 then -21638016 else 21700224) else (if Nat.ble i 43690752 then 21762432 else -22073472)) else (if Nat.ble i 44810497 then (if Nat.ble i 44623873 then -22260096 else -22353408) else (if Nat.ble i 45059329 then -22477824 else -22524480))))

def piece576 (i : ℕ) : ℤ :=
  (if Nat.ble i 46759680 then (if Nat.ble i 45868033 then (if Nat.ble i 45515521 then (if Nat.ble i 45370369 then -22602240 else -22685184) else (if Nat.ble i 45639936 then 22731840 else -22882176)) else (if Nat.ble i 46676737 then (if Nat.ble i 45992449 then -22944384 else -23286528) else (if Nat.ble i 46738945 then -23317632 else 23291712))) else (if Nat.ble i 48107520 then (if Nat.ble i 47236609 then (if Nat.ble i 47112192 then 23473152 else -23566464) else (if Nat.ble i 47485441 then -23690880 else 23970816)) else (if Nat.ble i 48736512 then (if Nat.ble i 48231936 then 24064128 else 24002784) else (if Nat.ble i 48874753 then -24349248 else -24468480))))

def piece592 (i : ℕ) : ℤ :=
  (if Nat.ble i 50969089 then (if Nat.ble i 50098177 then (if Nat.ble i 49289473 then (if Nat.ble i 49227264 then 24561792 else -24592896) else (if Nat.ble i 49476097 then -24686208 else -24966144)) else (if Nat.ble i 50720257 then (if Nat.ble i 50471425 then -25183872 else -25308288) else (if Nat.ble i 50761728 then 25287552 else -25432704))) else (if Nat.ble i 51404545 then (if Nat.ble i 51342336 then (if Nat.ble i 51093505 then -25494912 else 25588224) else (if Nat.ble i 51342337 then -25588224 else -25619328)) else (if Nat.ble i 51715585 then (if Nat.ble i 51466753 then -25650432 else -25805952) else (if Nat.ble i 51757056 then 25785216 else -25899264))))

def piece608 (i : ℕ) (e : Row) : ℤ :=
  (if Nat.ble i 53726977 then (if Nat.ble i 52835329 then (if Nat.ble i 52337665 then (if Nat.ble i 52088833 then -25961472 else -26085888) else (if Nat.ble i 52710913 then -26303616 else -26334720)) else (if Nat.ble i 53084161 then (if Nat.ble i 53021953 then -26428032 else -26459136) else (if Nat.ble i 53706241 then -26770176 else -26775360))) else (if Nat.ble i 54328321 then (if Nat.ble i 54017281 then (if Nat.ble i 53830657 then -26832384 else -26925696) else (if Nat.ble i 54203905 then -27019008 else -27081216)) else (if Nat.ble i 54514945 then (if Nat.ble i 54452737 then (at54452737 (address e)) else -27205632) else (if Nat.ble i 54577152 then 27205632 else -27205632))))

def piece624 (i : ℕ) : ℤ :=
  (if Nat.ble i 56443393 then (if Nat.ble i 55572481 then (if Nat.ble i 55074817 then (if Nat.ble i 54825985 then -27330048 else -27470016) else (if Nat.ble i 55247616 then 27263520 else -27703296)) else (if Nat.ble i 55945729 then (if Nat.ble i 55634689 then -27734400 else -27921024) else (if Nat.ble i 56318977 then -28076544 else -28138752))) else (if Nat.ble i 56941057 then (if Nat.ble i 56692225 then (if Nat.ble i 56567809 then -28200960 else -28263168) else (if Nat.ble i 56927232 then 28103328 else -28418688)) else (if Nat.ble i 57314305 then (if Nat.ble i 56961793 then -28392768 else -28574208) else (if Nat.ble i 57583873 then -28703808 else -28729728))))

def piece640 (i : ℕ) : ℤ :=
  (if Nat.ble i 63915264 then (if Nat.ble i 61053696 then (if Nat.ble i 58288896 then (if Nat.ble i 57874177 then -28854144 else 29035584) else (if Nat.ble i 60486913 then -30160512 else 30145824)) else (if Nat.ble i 62125056 then (if Nat.ble i 61627392 then 30710016 else 30958848) else (if Nat.ble i 62214912 then 30716064 else 31576608))) else (if Nat.ble i 64758529 then (if Nat.ble i 64143361 then (if Nat.ble i 64115712 then 31954176 else -31711392) else (if Nat.ble i 64613376 then 32203008 else -32301504)) else (if Nat.ble i 65318401 then (if Nat.ble i 64986624 then 32389632 else -32581440) else (if Nat.ble i 65608705 then -32700672 else 32758560))))

def piece656 (i : ℕ) : ℤ :=
  (if Nat.ble i 70170624 then (if Nat.ble i 68705280 then (if Nat.ble i 67640833 then (if Nat.ble i 66604033 then -33198336 else -33737472) else (if Nat.ble i 67792897 then -33525792 else 33971616)) else (if Nat.ble i 69175296 then (if Nat.ble i 68788225 then -34023456 else 34509888) else (if Nat.ble i 69783553 then -34521120 else 35007552))) else (if Nat.ble i 71829505 then (if Nat.ble i 71041537 then (if Nat.ble i 70571520 then 34904736 else -35443008) else (if Nat.ble i 71456257 then -35624448 else -35811072)) else (if Nat.ble i 74483712 then (if Nat.ble i 72437760 then 35837856 else 37127808) else (if Nat.ble i 74732545 then -37252224 else -37340352))))

def piece672 (i : ℕ) : ℤ :=
  (if Nat.ble i 77884417 then (if Nat.ble i 76267009 then (if Nat.ble i 76142593 then (if Nat.ble i 75313153 then -37552896 else -37946880) else (if Nat.ble i 76204801 then -37977984 else -38055744)) else (if Nat.ble i 77137921 then (if Nat.ble i 76681729 then -38237184 else -38444544) else (if Nat.ble i 77386753 then -38615616 else -38864448))) else (if Nat.ble i 80372737 then (if Nat.ble i 78506497 then (if Nat.ble i 77988097 then -38890368 else -39175488) else (if Nat.ble i 80144641 then -39942720 else -40108608)) else (if Nat.ble i 80642305 then (if Nat.ble i 80441856 then 39813984 else -40191552) else (if Nat.ble i 83427840 then 41306976 else 41803776))))

def piece688 (i : ℕ) : ℤ :=
  (if Nat.ble i 97175808 then (if Nat.ble i 95268097 then (if Nat.ble i 92116224 then (if Nat.ble i 91929600 then 45531936 else 45625248) else (if Nat.ble i 94749696 then 46952352 else -47221920)) else (if Nat.ble i 96215040 then (if Nat.ble i 95910912 then 47522592 else 47941632) else (if Nat.ble i 96263425 then -47719584 else 48165408))) else (if Nat.ble i 100942848 then (if Nat.ble i 99042048 then (if Nat.ble i 98578945 then -49154688 else 49098528) else (if Nat.ble i 100908288 then 50031648 else 50243328)) else (if Nat.ble i 103182337 then (if Nat.ble i 102684672 then 51176448 else -51425280) else (if Nat.ble i 104509440 then 52254720 else -52254720))))

def piece704 (i : ℕ) : ℤ :=
  (if Nat.ble i 163897344 then (if Nat.ble i 124381440 then (if Nat.ble i 113889024 then (if Nat.ble i 106334208 then 52990848 else 56496096) else (if Nat.ble i 114296832 then 56941056 else 61716384)) else (if Nat.ble i 154441728 then (if Nat.ble i 125411328 then 62705664 else 76961664) else (if Nat.ble i 156930049 then -78174720 else 81658368))) else (if Nat.ble i 177320449 then (if Nat.ble i 170436096 then (if Nat.ble i 169440768 then 84178656 else 84676320) else (if Nat.ble i 175454209 then -87175008 else -88108128)) else (if Nat.ble i 181910016 then (if Nat.ble i 179186689 then -89041248 else 90141120) else (if Nat.ble i 184882176 then 92130048 else -92120544))))

def piece720 (i : ℕ) : ℤ :=
  (if Nat.ble i 195803137 then (if Nat.ble i 194213376 then (if Nat.ble i 192430080 then (if Nat.ble i 191649025 then -95267232 else 95883264) else (if Nat.ble i 192748033 then -95821920 else 96795648)) else (if Nat.ble i 194807809 then (if Nat.ble i 194586624 then 96982272 else -96569280) else (if Nat.ble i 194959872 then 97168896 else -97066944))) else (if Nat.ble i 201484800 then (if Nat.ble i 200441088 then (if Nat.ble i 199632385 then -99238176 else 99626976) else (if Nat.ble i 201436416 then 100124640 else 99887040)) else (if Nat.ble i 203351040 then (if Nat.ble i 202431744 then 100622304 else 100820160) else (if Nat.ble i 205369344 then 102352896 else -102809952))))

def piece736 (i : ℕ) : ℤ :=
  (if Nat.ble i 220948993 then (if Nat.ble i 210560257 then (if Nat.ble i 209018880 then (if Nat.ble i 208694017 then -103743072 else 104509440) else (if Nat.ble i 209018881 then -104509440 else -104676192)) else (if Nat.ble i 212426497 then (if Nat.ble i 210795264 then 104516352 else -105609312) else (if Nat.ble i 218585089 then -108688608 else -109870560))) else (if Nat.ble i 224895744 then (if Nat.ble i 223810561 then (if Nat.ble i 223437313 then -111114720 else -111301344) else (if Nat.ble i 224211457 then -111043008 else 111540672)) else (if Nat.ble i 226423297 then (if Nat.ble i 226029313 then -112415904 else -112576608) else (if Nat.ble i 226444033 then -112597344 else 112586976))))

def piece752 (i : ℕ) : ℤ :=
  (if Nat.ble i 239590657 then (if Nat.ble i 235484929 then (if Nat.ble i 234116353 then (if Nat.ble i 228455424 then 113582304 else -116428320) else (if Nat.ble i 234351361 then -116268480 else -117112608)) else (if Nat.ble i 237047040 then (if Nat.ble i 235961857 then -117325152 else 117626688) else (if Nat.ble i 237828097 then -118258272 else -119165472))) else (if Nat.ble i 248216833 then (if Nat.ble i 241712640 then (if Nat.ble i 239694337 then -119191392 else 119959488) else (if Nat.ble i 246730753 then -122458176 else -123452640)) else (if Nat.ble i 251188992 then (if Nat.ble i 250566912 then 124365888 else 124676928) else (if Nat.ble i 252094465 then -125370720 else 125361216))))

def piece768 (i : ℕ) : ℤ :=
  (if Nat.ble i 260354305 then (if Nat.ble i 256476672 then (if Nat.ble i 255232512 then (if Nat.ble i 252737281 then -125702496 else 126698688) else (if Nat.ble i 256227840 then 127196352 else 127320768)) else (if Nat.ble i 256677121 then (if Nat.ble i 256621825 then -127372608 else -127682784) else (if Nat.ble i 258114817 then -128119104 else -129238848))) else (if Nat.ble i 262220545 then (if Nat.ble i 261100801 then (if Nat.ble i 260478721 then -129301056 else -129612096) else (if Nat.ble i 261902593 then -130295520 else -130171968)) else (if Nat.ble i 263091457 then (if Nat.ble i 262780417 then -130451904 else -130607424) else (if Nat.ble i 264522241 then -131322816 else -131571648))))

def piece784 (i : ℕ) : ℤ :=
  (if Nat.ble i 278166529 then (if Nat.ble i 269104897 then (if Nat.ble i 268406784 then (if Nat.ble i 265766401 then -131944896 else 133913088) else (if Nat.ble i 268752385 then -133437888 else -133603776)) else (if Nat.ble i 276175873 then (if Nat.ble i 269471233 then -134053920 else -137128896) else (if Nat.ble i 277171201 then -137626560 else -138124224))) else (if Nat.ble i 285486337 then (if Nat.ble i 284159233 then (if Nat.ble i 283468033 then -141052320 else -141099840) else (if Nat.ble i 285403393 then -141721920 else -141773760)) else (if Nat.ble i 286191361 then (if Nat.ble i 286025473 then -142032960 else -142121088) else (if Nat.ble i 286212097 then -142126272 else -142162560))))

def piece800 (i : ℕ) : ℤ :=
  (if Nat.ble i 293801473 then (if Nat.ble i 289260289 then (if Nat.ble i 289135873 then (if Nat.ble i 287165953 then -142613568 else -143588160) else (if Nat.ble i 289170433 then -143877600 else -143650368)) else (if Nat.ble i 290877697 then (if Nat.ble i 289384705 then -143712576 else -144459072) else (if Nat.ble i 291250945 then -144645696 else -145920960))) else (if Nat.ble i 313189633 then (if Nat.ble i 306906625 then (if Nat.ble i 299068417 then -148544064 else -152463168) else (if Nat.ble i 312961537 then -155454336 else -155573568)) else (if Nat.ble i 330690817 then (if Nat.ble i 317855233 then -157906368 else -164303424) else (if Nat.ble i 364843009 then -181332864 else -182203776))))

def piece816 (i : ℕ) : ℤ :=
  (if Nat.ble i 530952192 then (if Nat.ble i 503781121 then (if Nat.ble i 470707200 then (if Nat.ble i 428737536 then 213560064 else 234503424) else (if Nat.ble i 481178881 then -239047200 else -250296480)) else (if Nat.ble i 520915968 then (if Nat.ble i 516146688 then 256186368 else 258622848) else (if Nat.ble i 527219712 then 261722880 else 263589120))) else (if Nat.ble i 627720193 then (if Nat.ble i 537670656 then (if Nat.ble i 534781440 then 265073472 else 266948352) else (if Nat.ble i 543891456 then 270058752 else -312698880)) else (if Nat.ble i 655589376 then (if Nat.ble i 637756416 then 316229184 else 326633472) else (if Nat.ble i 666067968 then 330867072 else -346522752))))

def piece832 (i : ℕ) : ℤ :=
  (if Nat.ble i 1009525248 then (if Nat.ble i 904255489 then (if Nat.ble i 774102529 then (if Nat.ble i 760098816 then 378888192 else -384765120) else (if Nat.ble i 864608256 then 431142912 else -450759168)) else (if Nat.ble i 983384064 then (if Nat.ble i 941580289 then -469048320 else 489950208) else (if Nat.ble i 986093568 then 489376512 else 500988672))) else (if Nat.ble i 1254928896 then (if Nat.ble i 1023708672 then (if Nat.ble i 1016243712 then 504347904 else 508080384) else (if Nat.ble i 1192402944 then 594459648 else 623021760)) else (if Nat.ble i 1317634560 then (if Nat.ble i 1276909057 then -634115520 else 654374592) else (if Nat.ble i 1502433792 then 746483904 else 957334464))))

def piece848 (i : ℕ) : ℤ :=
  (if Nat.ble i 5019828480 then (if Nat.ble i 3367650816 then (if Nat.ble i 2707902720 then (if Nat.ble i 1994125824 then 991459008 else 1333048464) else (if Nat.ble i 3308179969 then -1641072960 else 1670497344)) else (if Nat.ble i 4148651520 then (if Nat.ble i 3409454592 then 1691399232 else 2059836480) else (if Nat.ble i 4476446208 then 2223153216 else 2481090192))) else (if Nat.ble i 5330066688 then (if Nat.ble i 5098722048 then (if Nat.ble i 5051858688 then 2496498768 else 2519878608) else (if Nat.ble i 5191204608 then 2565985104 else 2634664464)) else (if Nat.ble i 8982148608 then (if Nat.ble i 5522690305 then -2729721744 else 4437158688) else (if Nat.ble i 9015879169 then -4454925984 else 4621418784))))

def piece864 (i : ℕ) : ℤ :=
  (if Nat.ble i 21260450304 then (if Nat.ble i 13029857280 then (if Nat.ble i 10875331584 then 5378374368 else 6446751840) else (if Nat.ble i 16781294593 then -8286942528 else (if Nat.ble i 17212741632 then 8499928896 else 10509522048))) else (if Nat.ble i 88229450112 then (if Nat.ble i 86167902337 then -42382593372 else 43395554028) else (if Nat.ble i 89624982912 then 44087815020 else (if Nat.ble i 100724525952 then 49577232396 else 53640002604))))

def convert (e : Row) : ℤ :=
  let i := 2 * e.1.natAbs + (if e.1 < 0 then 1 else 0)
  (if Nat.ble i 24447745 then (if Nat.ble i 7962625 then (if Nat.ble i 3483648 then (if Nat.ble i 1804032 then (if Nat.ble i 559872 then (piece0 i) else (if Nat.ble i 1244160 then (piece16 i) else (piece32 i))) else (if Nat.ble i 2363905 then (piece48 i) else (if Nat.ble i 2840832 then (piece64 i) else (piece80 i)))) else (if Nat.ble i 5391361 then (if Nat.ble i 3981313 then (piece96 i) else (if Nat.ble i 4852224 then (piece112 i e) else (piece128 i))) else (if Nat.ble i 6511104 then (if Nat.ble i 5909761 then (piece144 i e) else (piece160 i)) else (if Nat.ble i 7050241 then (piece176 i) else (piece192 i))))) else (if Nat.ble i 13644289 then (if Nat.ble i 10139905 then (if Nat.ble i 8667649 then (piece208 i) else (if Nat.ble i 9414144 then (piece224 i) else (piece240 i e))) else (if Nat.ble i 11570689 then (if Nat.ble i 11010817 then (piece256 i) else (piece272 i e)) else (if Nat.ble i 12524545 then (piece288 i) else (piece304 i)))) else (if Nat.ble i 18434305 then (if Nat.ble i 15261697 then (piece320 i) else (if Nat.ble i 16630273 then (piece336 i) else (piece352 i))) else (if Nat.ble i 21669120 then (if Nat.ble i 20321280 then (piece368 i) else (piece384 i e)) else (if Nat.ble i 23245057 then (piece400 i e) else (piece416 i e)))))) else (if Nat.ble i 66279168 then (if Nat.ble i 37241857 then (if Nat.ble i 27910657 then (if Nat.ble i 25484545 then (piece432 i e) else (if Nat.ble i 26977537 then (piece448 i e) else (piece464 i e))) else (if Nat.ble i 31021057 then (if Nat.ble i 29590273 then (piece480 i e) else (piece496 i e)) else (if Nat.ble i 33509377 then (piece512 i e) else (piece528 i)))) else (if Nat.ble i 49102849 then (if Nat.ble i 41064193 then (piece544 i) else (if Nat.ble i 45183745 then (piece560 i) else (piece576 i))) else (if Nat.ble i 54577153 then (if Nat.ble i 51964417 then (piece592 i) else (piece608 i e)) else (if Nat.ble i 57625345 then (piece624 i) else (piece640 i))))) else (if Nat.ble i 252557568 then (if Nat.ble i 104509441 then (if Nat.ble i 74836225 then (piece656 i) else (if Nat.ble i 83607552 then (piece672 i) else (piece688 i))) else (if Nat.ble i 206827777 then (if Nat.ble i 185345281 then (piece704 i) else (piece720 i)) else (if Nat.ble i 226464768 then (piece736 i) else (piece752 i)))) else (if Nat.ble i 366584833 then (if Nat.ble i 265019905 then (piece768 i) else (if Nat.ble i 286295041 then (piece784 i) else (piece800 i))) else (if Nat.ble i 1930314240 then (if Nat.ble i 697462273 then (piece816 i) else (piece832 i)) else (if Nat.ble i 9351912960 then (piece848 i) else (piece864 i)))))))

end Bilayer.Triplet.Cluster.Stamp.Paired.Forward.Proofs
